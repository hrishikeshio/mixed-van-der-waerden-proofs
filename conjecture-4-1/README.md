# A proof of Maran, Reddy, Sharma and Tripathi's Conjecture 4.1

On a board numbered 1 through 58, mark **1, 9, 16, 23, 30, 37, 44 and 51**. Every group of nine equally spaced numbers touches a mark. If you add square 59, eight marks can no longer do the job, however you place them. The 2018 authors knew this example and predicted the exact tipping point for an infinite family of similar games. [Original paper, Table 3 and Conjecture 4.1](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16)

## Statement and lower bound

Let $p$ be an odd prime for which $k=p+2$ is composite. Then the first positive board length at which $p+1$ marks cannot hit every $k$-term arithmetic progression of positive step is $N=p(p+1)+3$. This is the paper's $w_2(p+2;p+2)$, since each of the first $p+1$ colors can occupy at most one position in a coloring avoiding a monochromatic pair of such a color.

For the board ending at $M=N-1$, the authors use the $p+1$ marks consisting of 1 and the numbers $ip+2$ for $1\le i\le p$. Only steps $d\le p$ fit. The two progressions of step $p$ start at 1 or 2 and meet 1 or $p+2$, respectively. For $d<p$, any $p$ consecutive terms visit every residue modulo $p$. The only unmarked sites of residue 2 are 2 and $M$. If a progression visits 2, this occurs within its first two terms, so $p$ terms later it visits the marked site $2+pd<M$. If it visits $M$, its last term, the site $M-pd>2$ is marked. This proves the lower bound. [Maran et al., Theorem 2.1](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=4)

## Finding a long progression of marks

For the upper bound, suppose exactly $p+1$ marks hit all progressions on $[1,N]$. Any smaller hitting set could be enlarged to this size. First assume $p\ge53$, and put $s=\lfloor p/3\rfloor$. Divide the board into $p-1$ full rows of $k$ sites and a tail of five sites. Each full row requires a mark. Reserving one mark per full row leaves two marks. Among the first $3s$ rows, considered in three consecutive groups of $s$ rows, some group contains neither extra mark. Each of its $s$ rows contains only its reserved mark. Here $3s\le p-1$ because $p$ is a prime greater than three.

Write the marks of this run as $h_i=b+ik+u_i$, for $0\le i<s$, with $1\le u_i\le k$. Consecutive marks are at most $k$ apart, so $u_i$ is nonincreasing. Each window of $t$ rows splits into $t$ disjoint progressions of length $k$ and step $t$. The $t$ marks have different residues modulo $t$. Sliding the window one row yields $h_{i+t}\equiv h_i\pmod t$ whenever the two indices exist. [Korsky, Lemma 2.1](https://arxiv.org/html/2606.01780v2#S2)

The two-row test makes every gap $h_{i+1}-h_i$ odd. The three-row test makes all gaps equal modulo three, since any ordered triple of distinct residues modulo three has equal successive differences modulo three. It follows that all the nonnegative deficits $u_i-u_{i+1}$ have one common residue $r\in\{0,2,4\}$ modulo six. Put $v_i=u_i+ri$. Since each deficit is at least $r$, this sequence is nonincreasing. Its entries agree modulo six and its total drop is at most $k-1$.

Choose $s-4\le t<s$ coprime to six. Every four consecutive integers contain such a $t$. Since $s\ge17$ and $p\le3s+2$, we have $6t\ge6(s-4)>k-1$. The sliding-window congruence gives $v_{i+t}\equiv v_i\pmod t$. Hence $v_i-v_{i+t}$ is a multiple of $6t$ between zero and $k-1$, and must vanish. Monotonicity forces equality along the windows from $i$ through $i+t$, which together cover the run. Thus all its marks are spaced by exactly $k-r$.

If $r=4$, the total offset drop is $4(s-1)>k-1$. If $r=0$, the least prime divisor $q$ of the composite integer $k$ satisfies $q\le\sqrt k\le s$, since $k\le3s+4$ and $s\ge17$. The first $q$ marks would all have the same residue modulo $q$, contrary to the $q$-row test. The only remaining spacing is $k-2=p$. Write $c$ for the common residue of the run modulo $p$.

## Extending the run

Call a site of residue $c$ interior if it has another site of that residue both before it and after it on the board. We show every interior site is marked. Suppose some interior site left of the run is missing. Choose the rightmost such site $x$. With $f,T$ the first and last marks of the run, $T=f+(s-1)p\ge x+sp$. Between $x$ and $T$ every site of residue $c$ is marked. Consider for every $1\le d\le s$ the progression

$$x-2d,\ x-d,\ x,\ x+d,\ldots,\ x+(p-1)d.$$

It has $p+2$ terms. Because $x$ is interior and $2s<p$, its left end lies on the board. Its right end is at most $T$. Its only site of residue $c$ is $x$, because $p$ is prime, $p\nmid d$ and zero is the only multiple of $p$ between $-2$ and $p-1$.

Choose one representative mark for each full row, preferring residue $c$ whenever present. To the right of $x$'s row and through the row containing $T$, every full row has a marked site of residue $c$. Indeed, the intervening full rows lie in $(x,T]$ and have at least $p$ sites, and the last row contains $T$. Their representatives cannot hit the displayed progressions. In the other direction, $2s<k$ means only $x$'s own row and possibly its immediate neighbor can supply a representative. A site in the tail has no representative and already belongs to the two extra marks if marked. For a missing interior site to the right of the run, reflect the board by sending each site to $N+1-x$. The reflected progression of marks has the same spacing. Partition the reflected board into full rows starting at 1 and a five-site tail, and choose representatives for this partition.

Four positive absolute distances from $x$ must therefore cover every $d\le s$. A representative of $x$'s own row has distance $u\le k-1=p+1$. The other neighbor's representative can hit only at distance $t=d$ or $t=2d$, so $t\le2s$ if useful. The two extra marks give distances $v,w$. Any of $u,v,w$ can hit for step $d$ only when its distance is $jd$ with $1\le j\le p-1$. A distance that never hits any test may be replaced by 1, so we may use $1\le v,w\le(p-1)s$.

## Four distances cannot cover the steps

For the eligible primes $p=53,61,67,73$ below 75, enumerate the step sets for each allowed distance. For $t$ enumerate $1\le t\le2s$ with eligible steps $d=t$ or $2d=t$. For $u,v,w$ enumerate positive distances up to their displayed bounds with eligible steps $d\mid z$ and $z/d\le p-1$. No union of the four sets covers all the integers 1 through $s$. [Reproducible finite arithmetic](check_arithmetic.py)

For $s\ge25$, let $L_s=\operatorname{lcm}(1,\ldots,s)$. Every tested step divides at least one usable distance, so $L_s$ would divide $tuvw$ and in particular

$$L_s\le(2s)(p+1)((p-1)s)^2\le 2s(3s+3)((3s+1)s)^2.$$

In fact $L_s$ is strictly larger than the last expression. Direct integer calculation checks $25\le s\le44$. For $s\ge45$, all the binomial coefficients $\binom{s}{j}$ divide $L_s$. For every prime power $q^a$, its contribution to the factorial valuation difference is zero or one, and only powers at most $s$ contribute. The binomial sum now gives $2^s\le(s+1)L_s$. At $s=45$, $2^s$ exceeds $(s+1)2s(3s+3)((3s+1)s)^2$. This polynomial in $s$ has nonnegative coefficients and degree seven, so its successive ratio is at most $(46/45)^7<2$ for $s\ge45$. The strict inequality persists by induction. This proves the obstruction for all remaining primes. [Integer calculations and induction constants](check_arithmetic.py)

Thus every interior site of residue $c$ must be marked. For each of residues 1, 2, 3 there is a length-$p+2$ progression of step $p$ starting with that number. If $c$ is one of these three residues, its column has $p+2$ sites, at least $p$ of which are marked. The other two progressions require at least two more marks. Otherwise its column has $p+1$ sites and at least $p-1$ marks, while all three progressions require separate marks. Both possibilities require at least $p+2$ marks, a contradiction.

## Smaller primes

The eligible primes below 53 are exactly 7, 13, 19, 23, 31, 37, 43 and 47. The authors give the case 7 in Table 3. HBreitkreutz provides finite unsatisfiability certificates for the remaining seven cases on the boards of the asserted lengths. Together with the argument above they establish Conjecture 4.1. [2018 paper, Table 3](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16) · [HBreitkreutz's fixed certificate archive](https://github.com/HBreitkreutz/open-math-agents/tree/72d259dc526d90fc2468217c22f93bedc6dd236d/research/erdos142/mixed-composite)

## How the proof was checked

Lean proves the full first-impossible-board statement for every eligible prime $p\ge53$. The formal preceding-board construction uses the equivalent marking described in HBreitkreutz’s finite-case archive. The final declaration is `Maran41.first_impossible`. Its axiom audit lists `propext`, `Classical.choice` and `Quot.sound`. [Standalone Lean proof](CompositeMarking.lean) · [HBreitkreutz’s archive](https://github.com/HBreitkreutz/open-math-agents/tree/72d259dc526d90fc2468217c22f93bedc6dd236d/research/erdos142/mixed-composite)

From the repository root, install the pinned dependencies with `lake update` and `lake exe cache get`. Then run

```sh
lake env lean conjecture-4-1/CompositeMarking.lean
python3 conjecture-4-1/check_arithmetic.py
python3 conjecture-4-1/check_small.py
sh conjecture-4-1/check_certificates.sh
```

The two Python programs use the standard library. The first checks the finite arithmetic in the proof. The second verifies the original $p=7$ case by exhaustive search. The shell script fetches and verifies HBreitkreutz’s certificates for the other seven small primes. [Certificate replay instructions and results](REPLAY.md)
