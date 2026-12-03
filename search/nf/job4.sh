echo $2 | nice ./nf4 $1 $(( RANDOM*32768+RANDOM )) 1 1 runs4/hits.db 2.35
