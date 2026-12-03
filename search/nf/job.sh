echo $2 | nice ./nf3 $1 $(( RANDOM*32768+RANDOM )) 1 1 runs3/hits.db 2.2
