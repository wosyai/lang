%%start
generic T;
unit(*!(u64[]),u64,u64) write = fn(view,index,value) { (*view)[index] = value; };
%%end
