#set page(width: 510pt,height: 775pt, margin:(x:36pt,y:39pt),footer:context [#set text(size:8pt,fill:rgb("#405470")); AI-assisted proof draft  ·  13 December 2026 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(font:"Libertinus Serif",size:10.9pt,fill:rgb("#142439"))
#set par(leading:0.58em, justify:true)
#let blue=rgb("#174db5")
#let head(t)=block(above:10pt,below:4pt)[#text(size:14pt,weight:"bold",fill:blue)[#t]]
#let title(t)=block(below:8pt)[#text(size:23pt,weight:"bold",tracking:-.35pt)[#t]]
#let tag(t)=block(below:6pt)[#text(font:"DejaVu Sans",size:8pt,weight:"bold",tracking:1pt,fill:blue)[#t]]
#let boxit(body)=block(fill:rgb("#edf3fc"),inset:10pt,width:100%,body)
#tag[NUMBER THEORY   /   A COUNTEREXAMPLE]
#title[Prime divisors between consecutive primes]
For consecutive primes $p_n,p_(n+1)$, let $F_n$ be the set of distinct primes dividing at least one integer strictly between them. Put $S_n=sum_(q in F_n) q$ and $W_n=abs(F_n)$. All logarithms are natural, and $p_1=2$. In 2020 Augusto Santi #link("https://mathoverflow.net/q/376217")[#text(blue)[[1]]] proposed an estimate for $S_n$ and a bound for $S_n/W_n$. Even the weaker of his two proposed upper bounds fails.
#boxit[
*An exact witness.* At $n=227$, the consecutive primes are $1433$ and $1439$.
$ F_227 = {2,3,5,7,41,239,359,479,719}. $
$ S_227/W_227 = 1854/9 = 206 > 454/sqrt(ln 227) approx 194.92. $
The inequality needs no rounding. Use $e<2.8$ to get $e^5<227$, and $206^2 dot 5>454^2$.]
#head[Check all five numbers by hand]
#align(center)[#table(columns:(auto,auto,auto,auto,auto),align:center,stroke:none,inset:6pt,fill:(x,y)=>if y==0 {rgb("#edf3fc")},
[1434],[1435],[1436],[1437],[1438],[$2 dot 3 dot 239$],[$5 dot 7 dot 41$],[$2^2 dot 359$],[$3 dot 479$],[$2 dot 719$])]
A larger example occurs at $n=143688$. Between $1923979$ and $1923983$, the three integers factor as $2^2 dot 5 dot 96199$, $3 dot 641327$, and $2 dot 961991$. Their six distinct prime divisors have mean $1699527/6=283254.5$, over three times the proposed limit of about $83392$.

Any finite list of examples leaves open the possibility that the bound holds eventually. The next result rules this out unconditionally.
#head[Theorem 1. The failure factor is unbounded]
Fix $a>0$. For a proportion tending to one of the primes $q in [X,2X]$, the gap containing $2q$ satisfies $S_n/W_n > a dot (2n)/sqrt(ln n)$. This is a statement about sampled primes $q$. A single gap can contain several such doubles.

*Proof.* Call a gap bad for this conclusion if its mean is at most the threshold. Let $r_n$ count the sampled doubles in that gap. When $r_n>0$, both endpoints are between $X$ and $8X$ by Bertrand's postulate. By the prime number theorem, $n$ is of order $X/(log X)$. Every sampled prime contributes its own distinct weight, so in a bad gap
$ X r_n <= S_n <= c_a X/(log X)^(3/2) W_n. $
Here $c_a$ is a constant depending only on $a$. The total of the $W_n$ over these gaps is at most
$ sum_(m<=8X) omega(m) <= 8X sum_(p<=8X) 1/p = O(X log log X), $
where $omega$ counts distinct prime divisors and the last sum runs over primes (Mertens' estimate). Thus bad gaps contain $O_a ((X log log X)/(log X)^(3/2))=o(X/(log X))$ sampled doubles. There are asymptotically $X/(log X)$ sampled primes. $square$
#pagebreak()
#tag[ANALYTIC NUMBER THEORY   /   THE CUMULATIVE SUM]
#title[What the sum can tell us about RH]
Let $A(x)=sum_(p_(n+1)<=x) S_n$ count only completed gaps. Define
$ J(y)=integral_2^y t/(log t) dif t quad (y>=2), quad M(x)=sum_(2<=k<=x/2) J(x/k). $
#boxit[
*Theorem 2.* The Riemann hypothesis is equivalent to the following upper bound holding for all sufficiently large primes $p$.
$ A(p) <= M(p) + 1/8 p^(3/2) log p. $
If RH is false, the bound fails infinitely often for every fixed positive coefficient in place of $1/8$. The forward implication assumes RH. This does not establish the bound unconditionally.]
#head[First remove the grouping into gaps]
Write $B(y)=sum_(q<=y) q$ over primes and let $C(x)=sum_(2<=k<=x/2) B(x/k)$. Thus $C$ counts a weight $q$ once per composite multiple $k q<=x$. The weight of any one integer $m$ is at most $m$, since the sum of its distinct prime factors is at most their product.

Within a completed gap of length $g$, a repeated factor must be at most $g$. Each such prime $q$ contributes excess weight at most $q floor(g/q)<=g$. So the cost of removing repeats is at most $g^2$. By Stadlmann #link("https://arxiv.org/pdf/2212.10867")[#text(blue)[[2, Thm. 1]]], $sum_(p_n<=x) (p_(n+1)-p_n)^2 << x^1.24$. In particular
$ 0 <= C(p)-A(p) << p^1.24 quad (p "prime"). $
#head[The average contradicts the proposed estimate]
By partial summation and the prime number theorem, $B(y) tilde.op y^2/(2 log y)$. Sum first over fixed $2<=k<=K$. The omitted tail is bounded by $x pi(x/K)$, since each prime $q<=x/K$ contributes at most $x$. Dividing by $x^2/(2 log x)$ and then sending $K$ to infinity gives, at $p=p_(N+1) tilde.op N log N$,
$ sum_(n<=N) S_n tilde.op (zeta(2)-1)/2 N^2 log N. $
The proposed $S_n=2n(log n)^(3/2)+O(n log n)$ would instead give a sum asymptotic to $N^2(log N)^(3/2)$. Thus that estimate also fails.
#head[RH implies the upper bound]
Under RH, Schoenfeld #link("https://doi.org/10.1007/s11139-022-00616-x")[#text(blue)[[3]]] gives $abs(pi(y)-"li"(y)) <= sqrt(y) log y/(8pi)$ for $y>=2657$. Partial summation bounds $abs(B(y)-J(y))$ by
$ (1+2/3)/(8pi) y^(3/2) log y + O(1), $
using the endpoint term and the integral of $sqrt(t) log t$. Summing over $k>=2$ up to $x/2$ costs $O(x)$ in constants. By integral comparison, $sum_(k>=2) k^(-3/2)<=2^(-3/2)+sqrt(2)<1.77$. Hence the leading coefficient is at most $1.77 dot 5/(24pi)<1/8$. Now $A<=C$ proves the claim.
#pagebreak()
#tag[ANALYTIC NUMBER THEORY   /   THE CONVERSE]
#title[Why a one-sided bound suffices]
Suppose the asserted upper bound holds at all large primes with some constant $K>0$. Between primes $A$ is constant while $M(x)+K x^(3/2) log x$ increases. The same bound therefore holds for all large real $x$.
#head[The cost of waiting for a gap to close]
For $op("Re") s>2$, write $H(s)=integral_1^infinity (C(x)-A(x)) x^(-s-1) dif x$. In fact this integral converges absolutely and defines a holomorphic function for $sigma=op("Re") s>1.24$. Completed gaps contribute $O(x^1.24)$ to the integrand before weighting. In an unfinished gap starting at $p_n$ of length $g$, the missing weight is at most $2p_n g$ by Bertrand. Integration over the gap costs at most $2g^2 p_n^(-sigma)$. Sum in dyadic blocks using [2] to obtain convergence.
#head[The transform and its singularities]
For $op("Re") s>2$ set $P(w)=sum_(q " prime") q^(-w)$ for $op("Re") w>1$, and put $I(s)=integral_2^infinity t^(1-s)/(log t) dif t$. Interchanging absolutely convergent sums and integrals gives
$ F(s) := integral_1^infinity (A(x)-M(x))x^(-s-1) dif x
= (zeta(s)-1)/s (P(s-1)-I(s))-H(s). $
Indeed, each jump at $k q$ contributes $q(k q)^(-s)/s$, and integrating $J(x/k)$ gives $k^(-s) I(s)/s$. The Euler product yields
$ P(w)= log zeta(w) - sum_(j>=2) P(j w)/j, quad I'(s)=-2^(2-s)/(s-2). $
The sum over $j$ is locally uniformly convergent for $op("Re") w>1/2$ by absolute convergence and geometric decay. Thus $P(s-1)-I(s)$ continues locally along the real interval $s>3/2$. At $2$ the two negative logarithms cancel. On $1/2<w<1$, $zeta(w)$ is nonzero by the alternating eta series.
#head[Positivity forces continuation throughout the half-plane]
The Mellin transform of $K x^(3/2) log x - (A(x)-M(x))$ is $K/(s-3/2)^2-F(s)$. Discard a bounded initial interval, changing the transform by an entire function. Its integrand before weighting is now nonnegative. Its abscissa of convergence cannot be a real point $b>3/2$, since there the transform has analytic continuation. Indeed, expand at a real point $a$ just right of $b$, with Taylor radius greater than $a-b$. Evaluating at $a-h<b$ inside this disk and summing the nonnegative terms $(h log x)^j/j!$ under the integral would give convergence there. Hence $F$ is holomorphic for $op("Re") s>3/2$.

To finish, $D(s)=s(F(s)+H(s))/(zeta(s)-1)$ is meromorphic throughout that half-plane and equals $P(s-1)-I(s)$ for $op("Re") s>2$. Its derivative must therefore agree throughout, by meromorphic continuation, with
$ (zeta'(s-1))/(zeta(s-1)) - dif/(dif s) sum_(j>=2) P(j(s-1))/j + 2^(2-s)/(s-2). $
A zero $rho$ of $zeta$ with $op("Re") rho>1/2$ would give this expression a strictly positive residue at $1+rho$, equal to its multiplicity. But the derivative of a meromorphic function always has residue zero, even at a pole. This contradiction excludes all such zeros. The functional equation gives RH. $square$
#v(2pt)
#text(size:8.6pt)[#link("https://mathoverflow.net/q/376217")[[1] A. Santi, MathOverflow 376217 (2020)]. #link("https://arxiv.org/abs/2212.10867")[[2] J. Stadlmann, arXiv:2212.10867v2]. #link("https://doi.org/10.1007/s11139-022-00616-x")[[3] L. Schoenfeld (1976), Cor. 1, as quoted by D. Johnston, Eq. (1.1)]. AI-generated draft for review. Priority unknown.]
