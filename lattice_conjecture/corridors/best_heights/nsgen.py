import random,subprocess
random.seed(5);H=[l.strip() for l in open('sd5')]
p=subprocess.Popen(['./mutn'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
tot=0
for i in range(3000):
    l=random.choice(H);p.stdin.write('%d %d %.2f 0 %s\n'%(i+1,random.choice([30,200,1000]),random.choice([-3,-2,-1,0]),l));p.stdin.flush();r=p.stdout.readline().strip();tot+=1
    w=r.split()[4::2]
    if w and all(any(x.count(a)!=x.count(b) for a,b in('ew','ns','ud')) for x in w):print(r)
