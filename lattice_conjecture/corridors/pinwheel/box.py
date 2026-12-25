import subprocess,itertools,sys,os
from concurrent.futures import ThreadPoolExecutor
def blk(T,L,K):
    """repeat strands of the cell T K times: start sites (cell numbering) and words"""
    N=[t*k for t,k in zip(T,K)];V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)};seen=set();o=[]
    for st,w in L:
        p0=(st//(T[1]*T[2]),st//T[2]%T[1],st%T[2])
        for c in itertools.product(*map(range,K)):
            p=tuple(a+b*t for a,b,t in zip(p0,c,T))
            if p in seen:continue
            q=p;W=''
            while 1:
                for ch in w:seen.add(q);W+=ch;q=tuple((a+b)%n for a,b,n in zip(q,V[ch],N))
                if q==p:break
            o+=[str((p[0]*N[1]+p[1])*N[2]+p[2]),W]
    return N,o
def test(T,L,K,box,off,sec,exe='./redb'):
    N,o=blk(T,L,K);return subprocess.run([exe,*map(str,N),str(sec),'1']+o,env=dict(os.environ,BOX=','.join(map(str,box+off))),capture_output=True,text=True).stdout.split('\n')[0]
if __name__=='__main__':
    T=(4,4,8);L=[(0,'eeunnuwwwnneeeuuwwwnneeeuuwwwsseeeunnuwwwsse'),(1,'esuwusesuwusesuwunenuwus'),(3,'esuwusesuwunenuwusesuwus')]
    ex=ThreadPoolExecutor(4)
    for box in((4,4,4),(5,5,5),(6,6,6),(7,7,7)):
        offs=[(0,0,0),(2,1,3),(1,2,5),(3,3,1),(0,2,6),(2,0,4),(1,3,0),(3,1,7)]
        print(box,list(ex.map(lambda o:test(T,L,(3,3,2),box,o,11),offs)),flush=True)
