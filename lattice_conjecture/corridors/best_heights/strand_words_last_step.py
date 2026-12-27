"""words12 -> words13 with 3 processes (about 15 minutes); run strand_words.py 12 first."""
import sys
from multiprocessing import Pool
from strand_words import ext
def f(w):return list(ext([w]))
if __name__=='__main__':
    W=open('words12').read().split()
    with Pool(3) as p,open('words13.tmp','w') as o:
        for r in p.imap(f,W,1000):
            for x in r:o.write(x+'\n')
