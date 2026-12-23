%%start
i32 visits = 0;
(i32,f64)(i32) pair = fn(x) { visits=visits+1; x,7.0 };
(i32,f64)(i32) outer = fn(x) {
 if(x<1){i32 step=x+1; pair(step)}else{x,9.0}
};
i32 a,f64 b = outer(0);
i32 c,f64 d = outer(3);
if(a!=1||b!=7.0||c!=3||d!=9.0||visits!=1){core.system_panic();};
%%end
