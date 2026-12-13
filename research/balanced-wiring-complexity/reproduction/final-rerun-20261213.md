# Reproduction completion, 2026-12-13

Fresh execution of the five outstanding scripts. Copied source from the research branch into /tmp/h4audit; git hash-object matched the Git blob in each case. Ran PYTHONHASHSEED=0 python -u FILE (assertions enabled); all five exit status 0. Stdout matches the historical expected output in README.md. Combined with the four earlier fresh reruns recorded in ../reproduction-and-priority.md, all nine recovered scripts have now been rerun successfully. This is reproducibility, not independent proof or a rerun of all 47 studies.

| File | Verified Git blob |
|---|---|
| ts660_s23.py | c4a75b2ef262f532d55eab122040bf79c8fcc1cd |
| ts660_s25_navigation.py | 77ef3cc6a131c84be2bfd3469282b7e142f75414 |
| ts660_s26.py | 7323c0fe1d56eb3b6a14de8855d83d11958edc5f |
| ts660_s27.py | 2f1f49b47910d2a8201f9b23b655a0d3d3d0e442 |
| ts660_fixed_signature.py | f313c15499bf8f3d859d8dab71c3bd7b64b4494c |

## Actual stdout

```text
ts660_s23.py:
one-hole: 220 families; 146 cyclic; 14856 representations; 57958 frame macro checks; PASS
two-hole: 14 machines; 709400 quotient states; 1153 rules; 4 accepting cycles; PASS

ts660_s25_navigation.py:
navigation starts: 48408 successful leaf returns: 16240 boundary exits: 448 stuck: 31720
PASS: each successful NEXT/PREV leaf return changes decoded rank by exactly +/-1

ts660_s26.py:
160 circuits; 88720 quotient states; 43592 edges; 943 rules; 73 true outputs; PASS
shared AND DAG m=2: 3 expansion steps, 4 cycle steps
shared AND DAG m=5: 31 expansion steps, 32 cycle steps
shared AND DAG m=10: 1023 expansion steps, 1024 cycle steps
shared AND DAG m=15: 32767 expansion steps, 32768 cycle steps

ts660_s27.py:
100 one-hole families; 67 cyclic; 5301 pushdown transitions; 19004 weighted summaries; exact minima agree; PASS

ts660_fixed_signature.py:
8 compilers; 1182 rules; 838 guard checks; 11820 decoding equations; 5910 arbitrary-substitution matches; 191 canonical simulation steps; PASS
```

No new H5 study, no Lean mechanization, no external reviewer contact. These checks are finite and do not certify the unbounded hierarchy or establish priority.
