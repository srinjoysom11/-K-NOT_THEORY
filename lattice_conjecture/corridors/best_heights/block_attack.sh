b=$1
for k in 1 2 3; do BLK=$b WR=2 STR=1 SKEW=1 RULE=table_S1.txt ./window_charges $k$b 400 6 table_pool.txt /dev/null >>bo$b 2>>be$b; done
