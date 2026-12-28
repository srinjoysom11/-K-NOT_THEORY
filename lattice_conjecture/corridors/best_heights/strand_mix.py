"""Cost of periodic strands with the table (best cutting, N letters in view), with 6 alpha <= L + C, and with their mix.
Unit 3/4 per site, so 1 is slope 4 and 18/17 is slope 34/9. args table N shape..."""
import sys,strand_cuts as cuts
if __name__=='__main__':
    N=int(sys.argv[2])
    for w in sys.argv[3:]:
        n=len(w);c=sum(w[i]!=w[i-1] for i in range(n))/n;v=cuts.best(w,N);q=(1+c)/1.5
        print('%-24s C/L %.2f table %.4f second %.4f | mix'%(w,c,v,q),' '.join('%.2f: %.4f'%(b,(1-b)*v+b*q) for b in(.05,.1,.15,.2,.3)),flush=True)
