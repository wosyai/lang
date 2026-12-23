%%start
struct copy Slot { i32 key; i32 tag; }
struct Buffer { Slot[] entries; i32 marker; }
unit(*Buffer,i32) mark=fn(target,value){ (*target).marker=value; };
%%end
