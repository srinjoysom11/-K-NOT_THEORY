# cyc.sh RC cycles secs
export KMAX=3 NOLINE=1 STR=1; RC=$1; export RC; cp shares_pool.txt pool$RC; python3 fit_shares.py pool$RC $RC T.$RC | head -1
for c in $(seq 1 $2); do
 for s in 1 2 3 4;do awk 'BEGIN{srand('$c$s')}{print rand()"\t"$0}' pool$RC|sort|cut -f2-|head -600>sd$RC.$s; TABLE=T.$RC timeout $(($3+60)) ./strand_shares $((1000*c+s)) $3 $((s+3)) sd$RC.$s > w$RC.$s & done; wait
 cat w$RC.?|grep '^[01]\.'|awk '$1>1.0001'|cut -d' ' -f2- >new$RC; echo "cycle $c worst $(cat w$RC.?|grep -v runs|sort -rg|head -1|cut -c1-110) | broken $(sort -u new$RC|wc -l) evals $(grep -h runs w$RC.?|awk '{s+=$4}END{print s}')"
 cat w$RC.?|grep '^[01]\.'|cut -d' ' -f2- >>pool$RC; sort -u pool$RC -o pool$RC; python3 fit_shares.py pool$RC $RC T.$RC | head -1
done
