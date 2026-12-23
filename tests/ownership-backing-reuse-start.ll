target triple = "wasm32-wasi"

declare i32 @main()

define void @_start() {
entry:
  call i32 @main()
  ret void
}

@ownership_large_successes = internal global i32 0, align 4
declare ptr @__real___wosy_core_alloc(i64, i64)
declare void @proc_exit(i32) #0
attributes #0 = { "wasm-import-module"="wasi_snapshot_preview1" "wasm-import-name"="proc_exit" }
define ptr @__wrap___wosy_core_alloc(i64 %size, i64 %alignment) {
entry:
  %p = call ptr @__real___wosy_core_alloc(i64 %size, i64 %alignment)
  %tracked = icmp eq i64 %size, 32768
  br i1 %tracked, label %inspect, label %return
inspect:
  %n = load i32, ptr @ownership_large_successes, align 4
  %null = icmp eq ptr %p, null
  br i1 %null, label %failed, label %count
failed:
  %code = add i32 %n, 32
  call void @proc_exit(i32 %code)
  unreachable
count:
  %next = add i32 %n, 1
  store i32 %next, ptr @ownership_large_successes, align 4
  br label %return
return:
  ret ptr %p
}
