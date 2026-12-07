; Compiler-owned lexical environments. Only authenticated typed storage
; contributes graph edges. Calls enter this runtime only for owned views.
;
; Fields: intrusive node list, payload, trace, drop, external roots,
; mark bit, intrusive marking worklist. Both lists are single-threaded.
%wosy.capture.node = type { ptr, ptr, ptr, ptr, i64, i1, ptr }
@__wosy_capture_nodes = internal global ptr null
@__wosy_capture_work = internal global ptr null
@__wosy_capture_collecting = internal global i1 false

declare ptr @__wosy_core_alloc(i64, i64)
declare void @__wosy_core_free(ptr)
declare void @__wosy_core_system_panic()
declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64)

; The initializing node starts with a temporary root but has no outgoing
; edges or payload obligations until the compiler publishes its exact value.
define ptr @__wosy_capture_new(i64 %payload_size, i64 %payload_align) {
entry:
  %header_end = getelementptr %wosy.capture.node, ptr null, i32 1
  %header_size = ptrtoint ptr %header_end to i64
  %small_align = icmp ult i64 %payload_align, 8
  %alignment = select i1 %small_align, i64 8, i64 %payload_align
  %align_minus_one = sub i64 %alignment, 1
  %align_inverse = xor i64 %align_minus_one, -1
  %header_padding = add i64 %header_size, %align_minus_one
  %payload_offset = and i64 %header_padding, %align_inverse
  %total = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %payload_offset, i64 %payload_size)
  %size = extractvalue { i64, i1 } %total, 0
  %overflow = extractvalue { i64, i1 } %total, 1
  br i1 %overflow, label %failed, label %allocate

allocate:
  %node = call ptr @__wosy_core_alloc(i64 %size, i64 %alignment)
  %missing = icmp eq ptr %node, null
  br i1 %missing, label %failed, label %initialize

initialize:
  %payload = getelementptr i8, ptr %node, i64 %payload_offset
  %next_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 0
  %payload_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 1
  %trace_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 2
  %drop_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 3
  %roots_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 4
  %mark_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 5
  %work_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 6
  %next = load ptr, ptr @__wosy_capture_nodes
  store ptr %next, ptr %next_slot
  store ptr %payload, ptr %payload_slot
  store ptr null, ptr %trace_slot
  store ptr null, ptr %drop_slot
  store i64 1, ptr %roots_slot
  store i1 false, ptr %mark_slot
  store ptr null, ptr %work_slot
  store ptr %node, ptr @__wosy_capture_nodes
  ret ptr %node

failed:
  call void @__wosy_core_system_panic()
  unreachable
}

; Only the owning declaration changes initialization state. After this
; point a collector can read exactly the initialized typed slots.
define void @__wosy_capture_initialize(ptr %node, ptr %trace, ptr %drop) {
entry:
  %trace_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 2
  %drop_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 3
  store ptr %trace, ptr %trace_slot
  store ptr %drop, ptr %drop_slot
  ret void
}

define ptr @__wosy_capture_payload(ptr %node) {
entry:
  %slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 1
  %payload = load ptr, ptr %slot
  ret ptr %payload
}

define void @__wosy_capture_hold(ptr %node) {
entry:
  %managed = icmp ne ptr %node, null
  br i1 %managed, label %retain, label %done

retain:
  %slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 4
  %roots = load i64, ptr %slot
  %added = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %roots, i64 1)
  %count = extractvalue { i64, i1 } %added, 0
  %overflow = extractvalue { i64, i1 } %added, 1
  br i1 %overflow, label %failed, label %store

store:
  store i64 %count, ptr %slot
  br label %done

done:
  ret void

failed:
  call void @__wosy_core_system_panic()
  unreachable
}

; The first field of a materialized view is its graph node. A callable
; with no capture still has the compact null view; a confined local view
; instead has a null owner field. Neither represents a managed component.
define ptr @__wosy_capture_view_owner(ptr %view) {
entry:
  %present = icmp ne ptr %view, null
  br i1 %present, label %read, label %empty

read:
  %owner = load ptr, ptr %view
  ret ptr %owner

empty:
  ret ptr null
}

define ptr @__wosy_capture_hold_view(ptr %view) {
entry:
  %owner = call ptr @__wosy_capture_view_owner(ptr %view)
  call void @__wosy_capture_hold(ptr %owner)
  ret ptr %owner
}

; Typed trace functions call this, but it never invokes their bodies
; recursively. A cycle enqueues each node exactly once per collection.
define void @__wosy_capture_mark_edge(ptr %node) {
entry:
  %managed = icmp ne ptr %node, null
  br i1 %managed, label %mark, label %done

mark:
  %mark_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 5
  %visited = load i1, ptr %mark_slot
  br i1 %visited, label %done, label %queue

queue:
  store i1 true, ptr %mark_slot
  %work_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 6
  %old_work = load ptr, ptr @__wosy_capture_work
  store ptr %old_work, ptr %work_slot
  store ptr %node, ptr @__wosy_capture_work
  br label %done

done:
  ret void
}

; Collect in three phases: mark from roots, detach all unreachable nodes,
; dispose detached payloads. Drop callbacks release typed *non-graph*
; obligations and must not publish new graph edges/roots.
define void @__wosy_capture_collect() {
entry:
  %nested = load i1, ptr @__wosy_capture_collecting
  br i1 %nested, label %return, label %begin

begin:
  store i1 true, ptr @__wosy_capture_collecting
  %head = load ptr, ptr @__wosy_capture_nodes
  br label %root_check

root_check:
  %root = phi ptr [ %head, %begin ], [ %root_next, %root_continue ]
  %end_of_roots = icmp eq ptr %root, null
  br i1 %end_of_roots, label %work_check, label %root_read

root_read:
  %external_pointer = getelementptr %wosy.capture.node, ptr %root, i32 0, i32 4
  %external = load i64, ptr %external_pointer
  %has_external = icmp ne i64 %external, 0
  br i1 %has_external, label %root_mark, label %root_continue

root_mark:
  call void @__wosy_capture_mark_edge(ptr %root)
  br label %root_continue

root_continue:
  %root_next_slot = getelementptr %wosy.capture.node, ptr %root, i32 0, i32 0
  %root_next = load ptr, ptr %root_next_slot
  br label %root_check

work_check:
  %node = load ptr, ptr @__wosy_capture_work
  %work_empty = icmp eq ptr %node, null
  br i1 %work_empty, label %detach_init, label %work_pop

work_pop:
  %work_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 6
  %work_next = load ptr, ptr %work_slot
  store ptr %work_next, ptr @__wosy_capture_work
  %trace_slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 2
  %trace = load ptr, ptr %trace_slot
  %has_trace = icmp ne ptr %trace, null
  br i1 %has_trace, label %trace_payload, label %work_check

trace_payload:
  %payload = call ptr @__wosy_capture_payload(ptr %node)
  call void %trace(ptr %payload)
  br label %work_check

detach_init:
  br label %detach_check

detach_check:
  %link = phi ptr [ @__wosy_capture_nodes, %detach_init ], [ %next_link, %retain ], [ %link, %detach ]
  %garbage = phi ptr [ null, %detach_init ], [ %garbage, %retain ], [ %candidate, %detach ]
  %candidate = load ptr, ptr %link
  %detach_end = icmp eq ptr %candidate, null
  br i1 %detach_end, label %drop_check, label %classify

classify:
  %next_link = getelementptr %wosy.capture.node, ptr %candidate, i32 0, i32 0
  %seen = getelementptr %wosy.capture.node, ptr %candidate, i32 0, i32 5
  %marked = load i1, ptr %seen
  br i1 %marked, label %retain, label %detach

retain:
  store i1 false, ptr %seen
  br label %detach_check

detach:
  %following = load ptr, ptr %next_link
  store ptr %following, ptr %link
  store ptr %garbage, ptr %next_link
  br label %detach_check

drop_check:
  %dead = phi ptr [ %garbage, %detach_check ], [ %dead_next, %drop_free ]
  %garbage_empty = icmp eq ptr %dead, null
  br i1 %garbage_empty, label %finished, label %drop_read

drop_read:
  %dead_next_slot = getelementptr %wosy.capture.node, ptr %dead, i32 0, i32 0
  %dead_next = load ptr, ptr %dead_next_slot
  %drop_slot = getelementptr %wosy.capture.node, ptr %dead, i32 0, i32 3
  %drop = load ptr, ptr %drop_slot
  %has_drop = icmp ne ptr %drop, null
  br i1 %has_drop, label %drop_invoke, label %drop_free

drop_invoke:
  %dead_payload = call ptr @__wosy_capture_payload(ptr %dead)
  call void %drop(ptr %dead_payload)
  br label %drop_free

drop_free:
  call void @__wosy_core_free(ptr %dead)
  br label %drop_check

finished:
  store i1 false, ptr @__wosy_capture_collecting
  br label %return

return:
  ret void
}

; Release one external root after the replacement/return root has been
; published. Cell-to-cell references are traced edges rather than roots.
define void @__wosy_capture_release(ptr %node) {
entry:
  %managed = icmp ne ptr %node, null
  br i1 %managed, label %release, label %done

release:
  %slot = getelementptr %wosy.capture.node, ptr %node, i32 0, i32 4
  %roots = load i64, ptr %slot
  %empty = icmp eq i64 %roots, 0
  br i1 %empty, label %failed, label %store

store:
  %count = sub i64 %roots, 1
  store i64 %count, ptr %slot
  %candidate = icmp eq i64 %count, 0
  br i1 %candidate, label %collect, label %done

collect:
  call void @__wosy_capture_collect()
  br label %done

done:
  ret void

failed:
  call void @__wosy_core_system_panic()
  unreachable
}
