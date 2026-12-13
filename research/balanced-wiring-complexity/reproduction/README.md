# Recovered reproduction material

Python 3 scripts extracted verbatim from Python fences in issue #660, with original source attribution and recorded output below. Run from this directory using `python <filename>`; the phase and signature audits import the adjacent Study 25 module, and Study 27 imports Study 23. No scripts rerun or checksums independently verified in this turn; these are historical expected outputs, not fresh results. Finite checks cannot certify the unbounded classifications. Review the code before running. The original standalone manuscript and other transient scripts are not available here.

### ts660_s23.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7650963105


```text
one-hole: 220 families; 146 cyclic; 14856 representations; 57958 frame macro checks; PASS
two-hole: 14 machines; 709400 quotient states; 1153 rules; 4 accepting cycles; PASS
```

### ts660_s24.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7651101829


```text
random directed steps: 5000 with protected cuts: 684 with cuts and hole migration: 556
largest random input: 1037 nodes; pruned: 17
full-tree fixture: 4095 nodes -> 3 nodes; cut roots: 2
PASS: transport, canonical cut, rewrite commutation, size bound
```

### ts660_s25.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7651348541


```text
scan H 2 tree nodes 7 cycle steps 18 rules 16
scan H 3 tree nodes 15 cycle steps 38 rules 26
scan H 4 tree nodes 31 cycle steps 78 rules 38
scan H 5 tree nodes 63 cycle steps 158 rules 52
scan H 6 tree nodes 127 cycle steps 318 rules 68
scan H 7 tree nodes 255 cycle steps 638 rules 86
scan single-invalid-leaf tests: 252
machines: 13 root fixtures: 40800 visited states: 257065 rules: 1275 accepting cycles: 4
larger canonical machine checks: 30
PASS
```

### ts660_s25_navigation.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7651437971


```text
navigation starts: 48408 successful leaf returns: 16240 boundary exits: 448 stuck: 31720
PASS: each successful NEXT/PREV leaf return changes decoded rank by exactly +/-1
```

### ts660_s26.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7651516337


```text
160 circuits; 88720 quotient states; 43592 edges; 943 rules; 73 true outputs; PASS
shared AND DAG m=2: 3 expansion steps, 4 cycle steps
shared AND DAG m=5: 31 expansion steps, 32 cycle steps
shared AND DAG m=10: 1023 expansion steps, 1024 cycle steps
shared AND DAG m=15: 32767 expansion steps, 32768 cycle steps
```

### ts660_s27.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7652051532


```text
100 one-hole families; 67 cyclic; 5301 pushdown transitions; 19004 weighted summaries; exact minima agree; PASS
```

### ts660_phase_audit.py, ts660_fixed_signature.py
Original: https://github.com/synthetic-research/transcendental-syntax/issues/660#issuecomment-7653567803


```text
39 compilers, 3985 phase tags, 210 recurrent scan SCCs, 3558 pairwise guard checks
119589 starts across all phase tags (including canonical), 363385 visited states, 6 accepting cycles; PASS
```


```text
8 compilers; 1182 rules; 838 guard checks; 11820 decoding equations; 5910 arbitrary-substitution matches; 191 canonical simulation steps; PASS
```
