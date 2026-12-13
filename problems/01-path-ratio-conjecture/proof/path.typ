#set page(width: 510pt,height: 697pt, margin:(x:36pt,y:39pt),footer:context [#set text(size:8pt,fill:rgb("#405470")); AI-assisted proof draft  ·  12 December 2026 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(font:"Libertinus Serif",size:11.4pt,fill:rgb("#142439"))
#set par(leading:0.58em, justify:true)
#let blue=rgb("#174db5")
#let head(t)=block(above:10pt,below:4pt)[#text(size:14pt,weight:"bold",fill:blue)[#t]]
#let title(t)=block(below:8pt)[#text(size:23pt,weight:"bold",tracking:-.35pt)[#t]]
#let tag(t)=block(below:6pt)[#text(font:"DejaVu Sans",size:8pt,weight:"bold",tracking:1pt,fill:blue)[#t]]
#tag[GRAPH THEORY   /   LINEAR ARRANGEMENTS]
#title[The path has the largest length ratio]
Label the vertices of a connected simple graph $G$ with $1, dots, n$, using each label once. Add up the absolute differences across edges. Let $D_min$ and $D_max$ be the least and greatest possible totals. Ferrer-i-Cancho, Gómez-Rodríguez and Esteban conjectured the following for trees #link("https://arxiv.org/pdf/2006.14069#page=31")[#text(blue)[[1]]].
#block(fill:rgb("#edf3fc"),inset:10pt,width:100%)[
*Theorem.* For every connected simple graph on $n >= 2$ vertices,
$ Gamma(G) := D_max(G)/D_min(G) <= (floor(n^2/2)-1)/(n-1), $
with equality exactly when $G$ is a path.]
#head[1. Count the leaves]
Let $T$ be a tree with $L$ leaves. The path joining labels $1$ and $n$ costs at least $n-1$. It misses at least $L-2$ leaves, each contributing a distinct extra edge. Hence
$ D_min(T) >= n-1+(L-2). $
Write $c=(n+1)/2$, $r_i=abs(i-c)$, $R=(n-1)/2$ and $M=floor(n^2/2)-1$. Each edge costs at most the sum of its endpoints’ distances from $c$. If $d_i$ is the degree at label $i$, then
$ D <= sum_i d_i r_i = 2 sum_i r_i + sum_(d_i >= 3) (d_i-2) r_i - sum_(d_i=1) r_i
  <= M + (L-2)R. $
Indeed, $2 sum_i r_i = floor(n^2/2)$, the degree sum gives $sum_(d_i >= 3)(d_i-2)=L-2$, and even the two closest distinct labels have radii summing to at least one.
#head[2. Attain the bound]
The path in natural order costs $n-1$. For even $n$, alternate between the two halves, starting and ending at the two middle labels. For odd $n$, start at $c$, then alternate below and above $c$, ending at $c+1$. Every edge attains its radius bound and the endpoint radii sum to one, giving $D_max=M$. Since $M/(n-1)>R$ for $n>=3$, any tree with more than two leaves has a strictly smaller ratio. The case $n=2$ is immediate.
#head[3. Allow cycles]
In a minimizing layout, the length-one edges form a forest. Extend it to a spanning tree $T$. Each of the $k$ omitted edges costs at least two in this layout and at most $n-1$ in any layout. Thus
$ Gamma(G) <= (D_max(T)+k(n-1))/(D_min(T)+2k). $
For $k>0$ this is a weighted mean of $Gamma(T)$ and $R$, strictly below the path ratio. #h(1fr) $square$
#v(3pt)
#text(size:9pt)[#link("https://arxiv.org/pdf/2006.14069#page=31")[#text(blue)[[1] R. Ferrer-i-Cancho, C. Gómez-Rodríguez and J. L. Esteban, arXiv:2006.14069, p. 31, after (40).]]]
#pagebreak()
#tag[SHARPENING   /   EQUALITY CASES]
#title[Which graphs come second?]
#block(fill:rgb("#edf3fc"),inset:10pt,width:100%)[
*Theorem.* For $n>=5$ the largest ratio among connected simple graphs other than the path is $Q=(n+1)/2-3/n$. The maximizers consist of three paths of lengths $1,a,b$ joined at one common endpoint, where $a,b>=1$ and $a+b=n-2$. For even $n$, both $a$ and $b$ must be even.]
#head[The barrier for trees]
For $L>=3$ the three smallest radii sum to $5/2$ for even $n$ and $2$ for odd $n$. Substitution into the degree bound on page one gives
$ D_max(T) <= n Q + (L-3)R, quad D_min(T) >= n+(L-3). $
Since $Q-R=1-3/n>0$, equality requires $L=3$ and $D_min=n$. Such a tree has one degree-three vertex, the hub. The path joining labels $1,n$ in a minimum layout omits exactly one edge, so one arm has length one. Conversely, order the other two arms as a path and insert the remaining leaf just after the hub. This costs $n$.
#head[Which tripods attain the bound?]
Equality requires the hub at an extreme, say $1$, the three leaves at the closest positions to $c$, and every edge straddling or touching $c$. For $n=2m$ the halves must alternate. If all three arms were odd, all leaves would lie in the upper half, impossible. Thus $a,b$ are even. Place their tips at $m-1,m$ and the short tip at $m+1$.
    
For $n=2m+1$ exactly two arms are odd. Put their tips at $m+1,m+2$ and the even tip at $m$. In both cases fill the remaining labels by parity of distance from the hub, using the lower $m$ labels at even distance. This fits because each odd arm contributes one more odd-distance vertex than even, each even arm contributes equal numbers, and the hub adds one even vertex.
#head[Why cycles cannot tie]
Use the spanning tree from page one with $k>0$. If it is a nonpath, the weighted mean is strictly below $Q$. Otherwise write $M=(n^2-1)/2-delta$, with $delta=1/2$ for even $n$ and $1$ for odd $n$. For $k>=2$ at most one omitted edge has length $n-1$, so
$ Q(n-1+2k)-[M+k(n-1)-1] = delta+2-9/n+2(k-2)(Q-R)>0. $
For $k=1$, if $D_min>=n+2$ then $Q(n+2)>M+n-1$. Otherwise the minimizing layout orders the path naturally and the chord skips one vertex. In any layout the total falls short of $M+n-1$ by at least one for odd $n$ and two for even $n$. Indeed, a full-length chord forces its intervening path vertex, labeled $z$, to lose $2r_z$ in the radius bound on its two edges. If $z$ is closest to $c$, the endpoints cannot use it, raising their combined radii from one to at least two. Otherwise $2r_z>=2$. For even $n$, a chord of length $n-2$ still joins opposite halves, so its two path edges cannot both cross. Shorter chords already lose two. Since $M+n-1-Q(n+1)=1+3/n-delta$, these losses suffice. #h(1fr) $square$
