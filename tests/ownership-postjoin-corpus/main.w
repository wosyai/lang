%%start
helper = namespace app "helper.w";
if (helper.inspect(true) != 6) { core.system_panic(); };
if (helper.inspect(false) != 6) { core.system_panic(); };
%%end
