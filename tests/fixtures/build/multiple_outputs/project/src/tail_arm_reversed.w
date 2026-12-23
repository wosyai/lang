%%start
(f64,i32)(i32) pair = fn(x){7.0,x};
(i32,f64)(i32) outer = fn(x){if(x<1){i32 step=x+1;pair(step)}else{x,9.0}};
%%end
