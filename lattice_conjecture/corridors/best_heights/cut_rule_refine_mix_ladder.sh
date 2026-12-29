export EXE=./strand_limit WC=24 OMP_NUM_THREADS=1 MIX=0.25
one(){ N=$1;T=$2;SEED=$3;shift 3; SEED=$SEED timeout $((T+400)) python3 cut_rule_refine_mix.py tab $N $T "$@" 2>&1; [ -s val${N}x1.txt ] && [ $N -lt 13 ] && { cat val${N}x1.txt >> val$N.txt; mv val${N}x1.txt used${N}x1.txt; }; wc -l val$N.txt; }
one 11 1500 100 1.10 1.09 1.08 1.07
one 12 2600 200 1.08 1.07 1.065 1.0585
one 13 1700 300 1.08 1.07 1.065 1.0585 1.055 1.05
