"""Compare band_search eval with the exact Python cost on all stored polygons. args: binary [every n-th]. Also re-checks words given on stdin with '-'."""
import sys,os,re,subprocess
H=os.path.dirname(os.path.abspath(__file__));R=os.path.join(H,'..','..','..')
src=open(os.path.join(H,'..','sharp_band','test_width1_band_theorem.py')).read().split("if __name__ ==")[0]
src=re.sub(r'sys\.path\.insert.*\n','',src).replace('from check_W_true_498 import sticks_with_jogs, load_polys, D','')
s2=open(os.path.join(H,'..','sharp_band','check_W_true_498.py')).read().split("if __name__ ==")[0]
sys.path.insert(0,os.path.join(H,'..','..','experiments','lattice_heights'));sys.path.insert(0,os.path.join(H,'..','sharp_band'))
G={'__name__':'x'};exec(s2,G);exec(src,G);f=G['band1_W_knot']
def one(w):
    r=[f(w,a) for a in range(3)];return [round(16*x[0]) for x in r]+[round(4*x[1]) for x in r]
if sys.argv[2:]==['-']:
    for l in sys.stdin:
        w=l.split()[-1];v=one(w);L=len(w);print(L,'excess %.4f'%(sum(v[:3])/16-.75*L+2),'one view %.4f'%(min(v[3:])/4-L/4+1),w)
    sys.exit()
n=int(sys.argv[2]) if len(sys.argv)>2 else 1;bad=k=0
for p in('arc_index/polygons.txt','lattice_conjecture/data/min_L_plus_C.txt'):
    p=os.path.join(R,p);E=[l.split() for l in subprocess.run([sys.argv[1],'eval',p],capture_output=True,text=True).stdout.splitlines()]
    W=[l.split()[-1] for l in open(p) if l.strip()];assert len(E)==len(W)==249
    for e,w in list(zip(E,W))[::n]:
        k+=1;v=one(w)
        if v!=list(map(int,e[2:])):bad+=1;print('DIFFERENT',e,v)
print('compared',k,'different',bad)
