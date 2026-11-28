# Finite verification for Conjecture 4.2

The eligible primes below the Lean cutoff are 5, 7, 11, 13, 17, 19, 23, 29, 31 and 37. Maran, Reddy, Sharma and Tripathi give the first two cases in Table 3. Deldor14 published the eight further finite certificates. [Original paper](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Deldor14’s certificate archive](https://github.com/Deldor14/open-math-agents/tree/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases)

Run the following from this directory. The first two commands require Python 3.9 or newer. The certificate replay runs on Linux or WSL with Python 3, a C compiler named `cc`, `curl`, and GNU `sha256sum`.

```sh
python3 check_small.py
python3 check_arithmetic.py
sh check_certificates.sh
```

`check_small.py` verifies the explicit markings on the boards of lengths 22 and 44. On the boards of lengths 23 and 45 it rules out every marking of size at most 6 and 8, respectively. It branches on each possible marked site of an unhit progression and prunes when too many disjoint progressions remain. The two searches visit 3,950 and 150,405 distinct states. [Exhaustive search](check_small.py)

`check_arithmetic.py` checks the finite three-distance obstruction for primes 41 through 53. The calculation considers 32 short-distance signatures and 2,776 unions of two long-distance signatures. It also verifies the remaining finite least-common-multiple inequalities and the induction constants. [Integer calculation](check_arithmetic.py)

`check_certificates.sh` downloads Deldor14’s original verifier, case metadata and eight certificate files at commit `6d79a1ea97e5a731ed89befca74c158718cfe3af`. It downloads the DRAT-trim source by Marijn Heule and Nathan Wetzler at commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. It checks every file’s SHA-256 before compiling or executing it. The original files and their licenses remain in their respective archives. [Replay script](check_certificates.sh) · [File digests](certificate-sha256.txt) · [DRAT-trim source](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

For each prime, Deldor14’s verifier checks explicit marking constructions, regenerates the formula for a hitting set on the claimed board, checks its SHA-256 against the original record, and passes the decompressed certificate to DRAT-trim. It requires the checker’s verified verdict. The encoding adds one clause per progression and records prefix counts along fixed-difference rows. A hypothetical hitting set of the stated size would satisfy the formula by assigning its actual prefix counts. [Pinned verifier and encoding](https://github.com/Deldor14/open-math-agents/blob/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases/verify.py)

| Prime | First impossible board | DRAT replay |
|---:|---:|---|
| 11 | 113 | Verified |
| 13 | 159 | Verified |
| 17 | 275 | Verified |
| 19 | 345 | Verified |
| 23 | 509 | Verified |
| 29 | 815 | Verified |
| 31 | 933 | Verified |
| 37 | 1,335 | Verified |
