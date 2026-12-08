%%start
struct Envelope { u64[] left; u64[] right; }
u64(u64) factory = fn(index) { index };
unit(*!(u64[]),u64,u64) _write = fn(view,index,value) { (*view)[index] = value; };
unit(*!(u64[]),u64,u64) _step = fn(view,index,value) { _write(&!(*view),index,value); };
unit(bool,u64,u64,u64,u64,u64,u64) inspect = fn(change,left_count,right_count,new_count,left_index,right_index,right_value) {
    u64[] left_backing = [factory; left_count];
    u64[] right_backing = [factory; right_count];
    Envelope original = { .left = left_backing; .right = right_backing; };
    _step(&!original.right,right_index,right_value);
    if (change) {
        u64[] fresh = [factory; new_count];
        original.left = fresh;
    } else {};
    Envelope moved = original;
    u64 seen = moved.right[right_index];
    _step(&!moved.left,left_index,seen);
    u64 observed = moved.left[left_index];
    moved.right[0] = observed;
};
%%end
