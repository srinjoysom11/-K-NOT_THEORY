# Import closure of a Lean file: prints "Module path" for every module it needs (transitively),
# including the implicit "import Init" of every file without "prelude". Comments are skipped.
import re, sys, os
# usage: closure.py ROOTFILE SRC_DIRS...  -> prints module names (dependency order not needed)
root=sys.argv[1]; dirs=sys.argv[2:]
pat=re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»]+(?:\s+[A-Za-z0-9_.«»]+)*)')
def find(m):
    rel=m.replace('.','/')+'.lean'
    for d in dirs:
        p=os.path.join(d,rel)
        if os.path.exists(p): return p
    return None
def strip_comments(t):
    out=[];i=0;depth=0
    while i<len(t):
        if t.startswith('/-',i): depth+=1;i+=2;continue
        if depth and t.startswith('-/',i): depth-=1;i+=2;continue
        if depth: i+=1;continue
        if t.startswith('--',i):
            j=t.find('\n',i); i=len(t) if j<0 else j; continue
        out.append(t[i]);i+=1
    return ''.join(out)
def imports(path):
    t=strip_comments(open(path,encoding='utf-8').read())
    out=[] if re.search(r'^\s*prelude\s*$',t,re.M) else ['Init']
    for line in strip_comments(open(path,encoding='utf-8').read()).split('\n'):
        s=line.strip()
        if s.startswith('--') or s=='' or s.startswith('/-') : continue
        if s in ('prelude','module') or s.startswith('module') : continue
        m=pat.match(line)
        if m: out+=m.group(1).split(); continue
        if s.startswith(('import','public','meta','private')): continue
        break
    return out
seen=set(); stack=[(None,root)]; mods=[]
first=True
while stack:
    name,path=stack.pop()
    for i in imports(path):
        if i in seen: continue
        seen.add(i); p=find(i)
        if p is None: print('MISSING',i,file=sys.stderr); continue
        mods.append((i,p)); stack.append((i,p))
for m,p in sorted(mods): print(m,p)
