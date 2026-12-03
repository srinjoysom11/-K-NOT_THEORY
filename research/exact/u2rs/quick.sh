#!/bin/bash
# Fast Aeneas check of a few functions: ./quick.sh fn1 fn2 ...   (everything else is made opaque in a scratch copy)
# Output: errors only. Used to iterate on the rewrites; ./aeneas.sh does the real run.
cd "$(dirname "$0")" || exit 1
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:/opt/aeneas/charon/charon/target/release:$PATH
export RUSTFLAGS="--cfg charon -Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(charon)"
S=${QUICK_DIR:-/tmp/u2rs_quick}
rm -rf "$S"; mkdir -p "$S"; cp -r Cargo.toml Cargo.lock src "$S"/
python3 - "$S" "$@" <<'PY'
import re,sys
d=sys.argv[1]; keep=set(sys.argv[2:])
for f in ['search.rs','gw3.rs','reducer.rs']:
    p=d+'/src/'+f; L=open(p).read().split('\n'); out=[]
    for i,l in enumerate(L):
        m=re.match(r'^\s*(pub )?fn (\w+)',l)
        if m and m.group(2) not in keep and 'charon::opaque' not in (out[-1] if out else ''):
            ind=re.match(r'^\s*',l).group(0)
            out.append(ind+'#[charon::opaque]')
        out.append(l)
    open(p,'w').write('\n'.join(out))
PY
cd "$S"
charon cargo --preset=aeneas --start-from crate -- --lib 2>&1 | grep -a "^error\|panicked" | head
timeout ${AE_TIMEOUT:-3000} /opt/aeneas/ws/_build/install/default/bin/aeneas -backend lean u2rs.llbc -dest "$S/out" 2>&1 | tr '\r' '\n' | sed 's/\x1b\[[0-9;]*[a-zA-Z]//g' | grep -a "\[Error\]\|^Source\|Generated" | grep -v "^\[Info.*partial" | head -30
