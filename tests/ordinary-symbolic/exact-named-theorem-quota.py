"""The ordinary diagnostic quota must not change independent proof judgments."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

cli = Path(sys.argv[1]).resolve(strict=True)
manifest = """
[package]
name = "app"
default_target = "app"
source_root = "src"
[comments]
categories = []
[builders]
[runners]
[targets.app]
root = "src/main.w"
[targets.app.artifacts.main]
artifact = "RuntimeStdio"
[targets.app.artifacts.main.profiles.dev]
backend = "llvm"
output = "{output}"
builder = "never"
run_runner = "never"
[targets.app.profiles.dev]
main_artifact = "main"
"""




def theorem_cases():
    basic = """%%start
i16(i8,i16) leaf=fn(tag,value) { if(tag<0) {300} else {value} };
i16(i8,i16) producer=fn(tag,value) { i16 result=leaf(tag,value); result };
proof bounded for producer(selector,before)->(out)
where(selector>=0 && before>=10) ensures(out<=11) {}
%%end"""
    show = """%%start
u8(u8,u8) leaf=fn(tag,value) { if(tag<1) {}; 255-value };
u8(u8,u8) producer=fn(tag,value) { u8 result=leaf(tag,value); result };
proof checked for producer(selector,before)->(out)
where(selector>=1 && before>=10) ensures(out==255-core.old(before)) {
    core.show(out<=245);
    core.show(out==255-core.old(before));
    core.show(out<=250);
}
%%end"""
    mixed = """%%start
i16(bool,i16) leaf=fn(enabled,value) { if(enabled) {42} else {value} };
i16(bool,i16) producer=fn(enabled,value) { i16 result=leaf(enabled,value); result };
proof bound for producer(enabled,before)->(out)
where(!enabled && before>=10) ensures(out<=11) {}
%%end"""
    called = """%%start
i8(i8) leaf=fn(n) { if(n<0) {-3} else {7} };
i8(i8) producer=fn(n) { i8 result=leaf(n); result };
proof bounded for producer(entry)->(out) ensures(out==7) { core.show(out<7); }
%%end"""
    constant = """%%start
i16(i16,i16) leaf=fn(tag,value) { if(tag>=0) {value} else {4} };
i16(i16,i16) producer=fn(tag,value) { i16 result=leaf(tag,value); result };
proof canonical for producer(selector,before)->(out)
where(selector>=0 && before==7) ensures(out==7) {}
unit(i16,i16) consumer=fn(tag,value) {
    core.narrow(tag>=0,{.stdout="";.stderr="IGNORE";.code=239;.files=[];});
    core.narrow(value==7,{.stdout="";.stderr="IGNORE";.code=239;.files=[];});
    i16 observed=producer(tag,value);
    core.require(observed!=7,{.stdout="";.stderr="CONSTANT";.code=240;.files=[];});
};
%%end"""
    unary = """%%start
u8(u8) select_value=fn(value) { if(value<5) {value} else {7} };
u8(u8) producer=fn(value) { u8 result=select_value(value); result };
proof bounded for producer(entry)->(out) where(entry>=1 && entry<=10) ensures(out<=7) {}
unit(u8) consume=fn(input) {
    core.narrow(input>=1,{.stdout="";.stderr="LOW";.code=241;.files=[];});
    core.narrow(input<=10,{.stdout="";.stderr="HIGH";.code=241;.files=[];});
    u8 observed=producer(input);
    u8 fixed_result=producer(8);
    core.require(fixed_result==7,{.stdout="";.stderr="FIXED";.code=242;.files=[];});
    core.require(observed!=5,{.stdout="";.stderr="UNREACHABLE";.code=242;.files=[];});
    if(input==3) { core.require(observed!=3,{.stdout="";.stderr="UNARY";.code=243;.files=[];}); };
    if(input>=5) { core.require(observed==7,{.stdout="";.stderr="UPPER";.code=242;.files=[];}); };
};
%%end"""
    return (
        ("declared-unary-refutation", unary, 243),
        ("declared-unary-proof", unary.replace("observed!=3","observed==3"), 0),
        ("scalar-proof", basic.replace("before>=10","before==10"), 0),
        ("scalar-refutation", basic, 1),
        ("constant-refutation", basic.replace("selector>=0","selector<0"), 1),
        ("shown-proof", show, 0),
        ("shown-goal-refutation", show.replace("ensures(out==255-core.old(before))","ensures(out==246)"), 1),
        ("shown-step-refutation", show.replace("core.show(out<=245)","core.show(out<1)"), 1),
        ("mixed-proof", mixed.replace("before>=10","before==10"), 0),
        ("mixed-refutation", mixed, 1),
        ("calling-refutation", called, 1),
        ("calling-proof", called.replace("out==7","out<=7").replace("out<7","out<=7"), 0),
        ("declared-constant-refutation", constant, 240),
        ("declared-constant-proof", constant.replace("observed!=7","observed==7"), 0),
    )


with tempfile.TemporaryDirectory(prefix="dev3-closed-theorems-quota") as stage:
    n=0
    for target,case,scope in product(("native","wasm-wasip1"),theorem_cases(),((),("--main-flow-only",),("--declared-package",))):
        label,program,code=case
        root=Path(stage)/str(n)
        (root/"src").mkdir(parents=True)
        (root/"wosy.toml").write_text(manifest.format(output=target))
        (root/"src/main.w").write_text(program)
        def check(*quota):
            return subprocess.run([cli,"check",*scope,*quota],cwd=root,capture_output=True,timeout=20)
        reference=check("--all-errors")
        expected=0 if scope==("--main-flow-only",) else code
        assert reference.returncode==expected,(target,label,scope,reference)
        if expected==1: assert b"proof obligation failed" in reference.stderr,reference
        if expected==240: assert reference.stderr==b"CONSTANT",reference
        if expected==243: assert reference.stderr==b"UNARY",reference
        result_tuple=lambda result:(result.returncode,result.stdout,result.stderr)
        for quota in ((),("--max-errors","2")):
            actual=check(*quota)
            assert result_tuple(actual)==result_tuple(reference),(label,target,scope,quota,actual,reference)
        assert not list((root/".wosy/outputs/check").glob("*"))
        n+=3
print(f"{n} theorem and constant-receipt checks agree in all quota modes")
