# A proof of Maran, Reddy, Sharma and Tripathi's Conjecture 4.2

Say you want to mark at least one number in every list of five equally spaced numbers. Six marks suffice on a board numbered 1 through 22. You can mark **1, 2, 5, 10, 15 and 20**. Add square 23 and six marks can no longer do the job, however you place them. The 2018 paper already knew this example. Its conjecture predicts the exact tipping point when five is replaced by any prime number greater than three. [Original paper, Conjecture 4.2, p. 900](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16)

## Theorem

For every prime $p>3$, the first board size at which $p+1$ marks cannot hit every $p$-term arithmetic progression is

$$w_2(p;p+2)=p(p-1)+3.$$

Here a progression has a positive integer step. Let $N=p(p-1)+3$. At $N-1$ mark the $p-1$ positive multiples of $p$, plus 1 and 2. Every progression of step below $p$ visits every residue class modulo $p$. A progression of step $p$ must start at 1 or 2. No larger step fits. Thus it suffices to rule out $p+1$ marks on $[1,N]$. A smaller set of marks could always be enlarged to $p+1$.

## A long run in one column

First take $p\ge41$. Split the board into $p-1$ full rows of $p$ consecutive sites, followed by a partial row of three. Each full row is itself a progression, so it has at least one mark. Just two marks remain after allocating one to every full row. At most two full rows have several marks. Therefore at least $p-3$ rows with exactly one mark occur in at most three runs. There is a run of at least $s=\lceil(p-3)/3\rceil=\lfloor p/3\rfloor$ consecutive rows with one mark each. Keep $s$ of them.

Write the marks in the run as $h_i=b+(i-1)p+u_i$ with offsets $1\le u_i\le p$. The offsets are nonincreasing because consecutive marks cannot be farther than $p$ apart. In any $t$ consecutive rows of this run, the $tp$ sites split into $t$ disjoint progressions of step $t$. Their $t$ marks therefore have distinct residues modulo $t$. Sliding by one row gives $u_i\equiv u_{i+t}\pmod t$. The block argument is also given by Korsky. [Korsky, Lemma 2.1](https://arxiv.org/html/2606.01780v2#S2)

The two-row test forces constant parity of the $u_i$. The three-row test makes $h_i\bmod3$ repeat a permutation of the three residues. Every such permutation is affine in $i$ with slope 1 or 2. If that slope differed from $p\bmod3$, each deficit $u_i-u_{i+1}$ would be positive and even. At most three deficits can equal 2. The $p-2$ disjoint progressions of step $p-2$ in the first $p(p-2)$ sites require marks in all $p-2$ residues. The $p+1$ marks therefore have only three repeat occurrences, and every gap equal to $p-2$ has its own repeat occurrence at its right endpoint. Consequently $u_1-u_s\ge4(s-1)-6>p-1$ for $p\ge41$, a contradiction. Thus all offsets agree modulo 6.

Choose an integer $t$ coprime to 6 among $s-4,\ldots,s-1$. Here $s\ge13$ and $6t\ge6(s-4)>3s+1\ge p-1$. The difference $u_i-u_{i+t}$ is divisible by $6t$ and has absolute value at most $p-1$, so it is zero. Monotonicity on the overlapping windows makes the whole run a single column, of residue $c\bmod p$.

## Extending the column across the board

If a site of column $c$ is unmarked, choose one closest to the run on its side, including a site in the final partial row when applicable. Call it $x$. Consider the $p$-term progressions starting at $x$ and moving **towards** the run with steps $d=1,\ldots,s$. Every progression fits before the far end of the run since those $s$ rows have $sp$ sites. Its only column-$c$ site is $x$, as $p$ is prime and $d<p$.

In the part of the board from $x$ through the run, each intervening full row already has its mark in column $c$. Reserve one such mark in each of these rows, and reserve any mark in every other full row. The only possible marked points outside column $c$ on the rays are the two global excess marks and the one reserved mark of $x$'s own row, if it is a full row. That last mark, when usable, has distance at most $p-1$ from $x$.

This would give three offsets $u,v,w$, one bounded by $p-1$, such that for **every** $1\le d\le s$ an offset $z\in\{u,v,w\}$ is one of $d,2d,\ldots,(p-1)d$. Unused offsets may be discarded. The next calculation rules this out.

## The three distances are insufficient

For $p=41,43,47,53$ it suffices to consider $d\le13$ and the common upper bound $p-1\le52$. For each possible offset $z$, record the steps $d\le13$ it can hit, namely those with $d\mid z$ and $1\le z/d\le52$. The short offset ranges from 1 to 52. Each long offset can be restricted to 1 through 676. There are 32 distinct short signatures and 134 long signatures. None of the 2,776 distinct unions of two long signatures completes a short signature to all 13 steps. Empty signatures cannot help. [Reproducible integer calculation](check_arithmetic.py)

For larger primes put $D_s=\operatorname{lcm}(1,\ldots,s)$. If the offsets covered every step, $D_s$ would divide the product of the positive usable offsets. Each long offset can be restricted to $(p-1)s$, so $D_s\le(p-1)^3s^2$. The opposite strict inequality holds directly for $p=59,61,67$. For $p\ge71$, $s\ge23$ and $p\le3s+2$. Direct calculation gives $D_s>(3s+2)^5$ for $23\le s\le40$. For $s\ge41$, every binomial coefficient $\binom sj$ divides $D_s$ by the prime valuation formula for factorials, hence $D_s\ge2^s/(s+1)$. At $s=41$ this exceeds $(3s+2)^5$. The ratio between successive values of $(s+1)(3s+2)^5$ is at most $(43/42)(128/125)^5<2$, so the strict bound persists. Since $(p-1)^3s^2<p^5$, this excludes all remaining primes. [Exact checks and induction constants](check_arithmetic.py)

Every site of column $c$ must therefore be marked. If $c$ is 1, 2 or 3, this uses $p$ marks and leaves one for the two other step-$p$ progressions. If $c$ is another residue, it uses $p-1$ marks and leaves two for three step-$p$ progressions. The three progressions are disjoint in their respective columns. Both possibilities are impossible.

## Previously established small cases

The original paper's tables give $w_2(5;7)=23$ and $w_2(7;9)=45$. For $p=11,13,17,19,23,29,31,37$, Deldor14 supplied finite unsatisfiability certificates for $p+1$ marks on the board of length $p(p-1)+3$. The certificate generator lists every progression. Its count bounds follow from disjoint progressions within each row. These finite cases and the argument for every prime $p\ge41$ exhaust the conjecture. [Original paper, Table 3](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16) · [Deldor14's fixed certificate archive and verification instructions](https://github.com/Deldor14/open-math-agents/tree/6d79a1ea97e5a731ed89befca74c158718cfe3af/research/erdos142-parity/prime-cases)
## How the proof was checked

Lean proves the full first-impossible-board statement for every prime $p\ge41$, including the marking on the preceding board. The final declaration is `Maran42.first_impossible`. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. [Standalone Lean proof](PrimeMarking.lean)

From the repository root, install the pinned dependencies with `lake update` and `lake exe cache get`. Then run

```sh
lake env lean conjecture-4-2/PrimeMarking.lean
python3 conjecture-4-2/check_arithmetic.py
python3 conjecture-4-2/check_small.py
sh conjecture-4-2/check_certificates.sh
```

The two Python programs use the standard library. The first checks the finite arithmetic in the proof. The second verifies the original $p=5,7$ cases by exhaustive search. The shell script fetches and verifies Deldor14’s certificates for the remaining eight small primes. [Certificate replay instructions and results](REPLAY.md)
