%%start
struct Response { u32 status; }
u32 writes = 0;
Response() make_response = fn {
    writes += 1;
    { .status = 207 }
};
unit() exercise = fn {
    Response response =? make_response();
    if (&response == null) { core.system_panic(); } else {
        if (response.status != 207 || writes != 1) { core.system_panic(); };
    };
};
exercise();
%%end
