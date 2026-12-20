# The maximum perimeter of a convex equilateral 16-gon of diameter at most one

Zhonghan Wang · 12 December 2026

Among convex equilateral polygons with sixteen vertices and diameter at most one, the polygon constructed by Bingane and Audet uniquely maximizes the perimeter up to congruence. We use the difference body to bound radial displacements, reduce the possible edge signs to a single orbit and obtain rigidity from the closure equation. A Lean 4 proof covers both orientations and permits collinear boundary vertices.

## Result

**Theorem.** The maximum is
$$
\boxed{\,L_* = 16\sqrt{2-2c_*}\,}
= 3.135287888088616366393736828122\ldots .
$$
Here $c_*$ is the unique zero in $(0.9808,0.9809)$ of
$$
\begin{aligned}
P(c)={}&4096c^{12}-2048c^{11}-12288c^{10}+6656c^9+12800c^8-7680c^7\\
       &-4992c^6+3680c^5+192c^4-592c^3+192c^2-14c-1 .
\end{aligned}
$$
Equality holds precisely for Bingane–Audet's $A_{16}$ up to congruence. Weakly convex boundary subdivisions are included.

**Proof idea.** Consider the 16 successive step origins along half the boundary of the candidate’s difference body. Fifteen lie on the unit circle and one lies inside. At the same side length, the sum of all 16 inward radial displacements of any competitor cannot exceed that one displacement. This sharp bound leaves only one possible pattern of edge signs up to a change of start. A real projection of the closure equation then forces the other 15 displacements to vanish. All decimal bounds are rational. [verify.py](verify.py) checks the finite arithmetic using only integers and fractions.

**Formal verification.** [A16.reinhardt_explicit](lean/Statement.lean) states and proves the result without project-specific definitions in the theorem statement. Its inputs are 16 distinct vertices, equal side lengths, supporting half-planes and convex hull diameter at most one. Both orientations are allowed. [Section 8](#8-formal-verification) explains how to replay the exported proof without a Mathlib installation. [Root.lean](lean/Root.lean) also certifies a perimeter interval of width $10^{-90}$.

## 1. Boundary encoding, including ties

Use the plane as $\mathbb C$. A convex polygon traverses its boundary once in cyclic order. A segment, if admitted as a limit, has doubled length at most 2. We work with nonempty interior and positive side $s$.

For a counterclockwise polygon $K$ put $Q=K-K$. It is centrally symmetric about 0, contains 0 in its interior, and lies in the unit disk exactly when the diameter is at most one. The list of its oriented edges is the angular merge of those of $K$ and $-K$. Indeed the supporting face in each normal is the sum of the two supporting faces, by maximizing the linear functional separately. Parallel directed segments add their lengths. Split every such sum back into steps of length $s$, assigning one to each contributing edge, also retaining collinear subdivisions of $K$. On each face choose any order of its contributions. Use the antipodal order on its opposite face, interchanging the two summands. The multiplicities agree because negation exchanges $K$ and $-K$.

There are 32 steps. The half-turn preserves their cyclic order, has no fixed boundary point and squares to the identity, so its index shift is 16. Write the steps as $d_i=q_{i+1}-q_i$, with $q_{i+16}=-q_i$ and $d_{i+16}=-d_i$. Choose **any** start. Let $\epsilon_i=1$ for an edge from $K$ and $-1$ for one from $-K$. Then $\epsilon_{i+16}=-\epsilon_i$, and $\epsilon_i d_i$, $0\le i<16$, list the edges of $K$ once each. Consequently
$$
0=\tfrac12\sum_{i=0}^{15}\epsilon_i d_i=\sum_{i=0}^{15} b_i q_i,\qquad
b_i=(\epsilon_{i-1}-\epsilon_i)/2,\qquad \epsilon_{-1}=-\epsilon_{15}. \tag{1}
$$
This identity applies to arbitrary cuts through ties. Moving the start by one replaces the word by $(\epsilon_1,\ldots,\epsilon_{15},-\epsilon_0)$.

Conversely, given such a centrally symmetric convex list and signs satisfying (1), sort the signed edges around the full circle. They close and bound a convex polygon. To see this, start at any edge and project the successive steps onto its left normal. The increments are first nonnegative and then nonpositive, with total zero. Thus every edge supports the chain on its left, and the sorted directions make one circuit. The vectors span the plane because the original list does. In particular no angular gap is at least $\pi$, since a closed list confined to a closed half-plane through zero would be collinear. The merge just proved gives exactly $Q$, since the edge list fixes a polygon up to translation and the center fixes the translation. Sorting also proves uniqueness of $K$ up to translation for fixed signed steps.

## 2. The exact candidate

Set $t=\arccos c_*$, $s=\sqrt{2-2c_*}$, $\theta=\pi/16$, $S=\pi-16t$. In the remainder we study side $s$ exactly. Use
$$
\begin{aligned}
x&=\sin t-(2\cos t-1)\sin 4t, \qquad R=2(\sin 7t+x),\qquad A_*=1-R,\\
q^*_0&=R,\qquad
q_i^*=e^{\mathrm i\psi_i},\quad \psi_i=\pi/2+(i-8)t\quad(1\le i\le15),
\qquad q^*_{i+16}=-q_i^* .
\end{aligned}
$$
The following bounds are checked in Section 7.
$$
\begin{gathered}
0.19627037213032<t<0.19627037213033,\qquad
0<S<0.00127,\quad t+S<0.198,\\
0.0383<s^2<0.0385,\quad s>0.19595,\quad \sin t>0.195,\\
\sin 7t<R,\qquad 0.991900289<R<0.991900291 .
\end{gathered} \tag{2}
$$

Denote their convex hull by $Q^*$. In polar order these points form a strictly convex list. Each unit point is exposed by its tangent, and $\pm R$ are the unique horizontal extrema. Antipodal pairs put zero inside their convex hull, so polar order is boundary order. The 14 steps between successive unit points in the half-list have length $s$. The two remaining steps have squared length $(2x+\sin 7t)^2+\cos^2 7t$. Subtracting $s^2$ gives $P(\cos t)$, by the multiple-angle identities. Choose
$$
\begin{aligned}
\epsilon^*&=(-,+,+,-,+,-,-,+,+,-,-,+,-,+,+,-),\\
b^*&=(1,-1,0,1,-1,1,0,-1,0,1,0,-1,1,-1,0,1).
\end{aligned}
$$
The imaginary component of (1) cancels in pairs. The real component vanishes since
$$
R=2(\sin 7t-\sin 5t+\sin 4t-\sin 3t+\sin t).
$$
The converse construction gives an equilateral polygon of diameter exactly one.

For an explicit identification, write $v_k=(\sin kt,\cos kt)$, $(x,y)=v_1-v_3+v_4-v_5$, and let $J$ reflect the first coordinate. Here $v_3+v_5=2\cos t\,v_4$, so the two formulas for $x$ agree. The vertices $p_0,\ldots,p_8$ are
$$
0,\ J(v_1-v_2),\ J(v_1-v_3),\ J(x,y),\ (x,y)+v_7,\ (x,y)+v_6,\ (x,y)+v_5,\ v_1,\ v_0.
$$
Set $p_{16-j}=Jp_j$ for $1\le j\le7$. Indeed $\epsilon_i^*d_i^*=p_{k+1}-p_k$ in the successive indices
$$
k=(12,4,5,13,6,14,15,7,8,0,1,9,2,10,11,3)
$$
modulo 16. To verify this list, substitute $q_0^*=p_4-Jp_4$, $q_i^*=v_{8-i}$ for $1\le i\le8$ and $q_i^*=Jv_{i-8}$ for $9\le i\le15$. To verify the order, write $\beta=\arg d_0^*$. The directions of $d_0^*,\ldots,d_{15}^*$ are $\beta$, then $\pi+(i-15/2)t$ for $1\le i\le14$, then $2\pi-\beta$. Strict convexity and $R>\sin 7t$ give $\pi/2<\beta<\pi-13t/2$. Adding $\pi$ for minus labels and sorting modulo $2\pi$ gives the indices $9,10,12,15,1,2,4,7,8,11,13,14,0,3,5,6$.

This is the construction of [Bingane–Audet, §3](https://arxiv.org/pdf/2105.10618#page=5), also written out in [Ayala Hoffmann–Ayala Coppola, (5.1)](https://arxiv.org/html/2611.23066v1#S5.SS2). The root is unambiguous on $0<t<\pi/16$ by the monotonicity check below.

## 3. Every competitive polygon has very little radial freedom

Scale any competitor of perimeter at least $L_*$ down to side $s$. We prove uniqueness at this fixed side. Write $p=s^2$, $a_i=1-|q_i|$ and $T=\sum_{i=0}^{15} a_i$, with deficits cyclic modulo 16. The perimeter of $Q$ is $32s$.

**Strip bound.** Its centered inradius exceeds $\cos(0.27)>0.963$. Otherwise a support line and its opposite put $Q$ inside the unit disk cut by a strip of half-width $\cos(0.27)$. The intersection has perimeter
$$
2\pi-4(0.27-\sin(0.27)) < 32(0.19595)<32s .
$$
This contradicts perimeter monotonicity. For completeness, in any direction the total variation of the boundary projection is twice the width, since the two boundary chains traverse the projection interval monotonically. Integrating over angles $[0,\pi]$ gives twice the perimeter on the variation side, as $\int_0^\pi|\cos(v-\gamma)|\,dv=2$ for each unit tangent. This proves monotonicity for both polygons and the circular arcs used here. Every split point is on the boundary. Hence $0\le a_i<0.037<p$.

**Step bounds.** Rotate $q_0$ to the positive real axis. Write $\phi_i$ for the increasing polar angles starting at 0 and $\alpha_i=\phi_{i+1}-\phi_i$. Every ray meets the boundary once since 0 is interior, and each step has 0 strictly on its left. Thus $0<\alpha_i<\pi$ even at a subdivision, and $\sum_{i=0}^{15}\alpha_i=\pi$. Put
$$
V(v)=2-2\cos v,\qquad g(a,b)=p(a+b-ab)-(a-b)^2 .
$$
For $a=a_i,\ b=a_{i+1}$ the cosine law gives
$$
p=(a-b)^2+(1-a)(1-b)V(\alpha_i),\qquad
g(a,b)=(1-a)(1-b)(V(\alpha_i)-p). \tag{3}
$$
Here $g\ge0$ because $(a-b)^2\le\max(a,b)^2\le p\max(a,b)$ and $a+b-ab\ge\max(a,b)$. Since $V(t)=p$, the excesses $E_i=\alpha_i-t$ are nonnegative with sum $S$. In particular $\alpha_i\le t+S<0.198$, so
$$
0\le g(a_i,a_{i+1})\le 0.396E_i .
$$

**A coarse bound.** Take a maximum deficit $M$. At least one neighbor of deficit $b$ projects onto the vertex ray at radius at most $1-M$. Otherwise their chord crosses that ray beyond the boundary point, contradicting convexity. The neighbors are on opposite sides of the ray, with positive projections. For that neighbor, with intervening angle $\alpha$, we have $0\le M-b\le(1-b)(1-\cos\alpha)<0.02$ since $1-\cos(0.198)<0.02$. If $M\ge0.023$, then $b>0.003$ and
$$
g(M,b)>0.0383(0.023+0.003-0.023\cdot0.003)-0.02^2
>0.000593>0.396 S .
$$
Hence $M<0.023$. Using $ab\le M(a+b)/2$ and $(a-b)^2\le M(a+b)$ in (3) gives
$$
2[0.0383(1-0.023/2)-0.023]\,T\le 0.396 S,\qquad T<0.017 .
$$

**Sharp bound.** In fact
$$
\boxed{T\le A_*<0.0081.} \tag{4}
$$
For $0\le z\le0.017$ define
$$
v(z)=\frac{p-z^2}{1-z}=1+z-\frac{1-p}{1-z},
\qquad f(z)=V^{-1}(v(z))-t
$$
using the inverse on $[0,\pi/2]$. On the stated $z$-interval, $v'(z)=1-(1-p)/(1-z)^2$ is positive and decreasing because $(1-0.017)^2>1-p$. Also $p\le v(z)<2$. Thus $f$ is increasing and concave, as $V$ is increasing and convex on that angle interval. Also $f(0)=0$.

For $z=a+b\le T$, (3) gives
$$
V(\alpha_i)=\frac{p-z^2+4ab}{1-z+ab}\ge v(z)
$$
because $v(z)<4$. If $T>0$, concavity yields $E_i\ge f(z)\ge z f(T)/T$. Summing gives $S\ge2f(T)$. In the candidate only the two steps incident to $q_0^*$ have excess, each $S/2$, so $f(A_*)=S/2$. Strict increase proves (4), which also holds for $T=0$.

One more consequence of (3) will be useful. Since $V'\ge 2\sin t$ on the step interval,
$$
0\le E_i\le \frac{p(a_i+a_{i+1})}{2\sin t\,(1-A_*)^2}
\le 0.11(a_i+a_{i+1}). \tag{5}
$$

## 4. Sign selection by a short integer calculation

Put $z=e^{\mathrm i\theta}$ and $W=\sum_{i=0}^{15}\epsilon_i z^i$. From (1),
$$
\sum b_i z^i=\tfrac12(z-1)W,\qquad D=\left|\sum b_i z^i\right|=\sin(\theta/2)|W|.
$$
The offsets $\delta_i=\phi_i-i\theta$ start and finish at 0, with increments $E_i-S/16$. The positive increments sum to at most $S$, and the negative increments have the same total magnitude. Thus the total variation is at most $2S$ and the range at most $S$. Subtract the midrange $\mu$ and put $w_i=e^{\mathrm i(\delta_i-\mu)}$. Thus $w_{16}=w_0$, $|w_i-1|\le S/2$ and $\sum |w_{i+1}-w_i|\le 2S$.

By (1), $|\sum b_i z^i w_i|\le\sum |b_i|a_i\le T$. Apply the same summation by parts as in (1) to the list $z^i(w_i-1)$, whose endpoints are negatives. Using $|z-1|<0.197$ gives
$$
\begin{aligned}
D&\le T+\tfrac12\sum_{i=0}^{15}
 |z^{i+1}(w_{i+1}-1)-z^i(w_i-1)|\\
 &\le T+(1+4\cdot0.197)S<0.0104 .
\end{aligned}
$$
As $\sin(\theta/2)>0.098$, we have $|W|<0.107$. A shift by $k$ multiplies $W$ by $z^{-k}$, since $\epsilon_i z^i$ is 16-periodic. Choose a shift placing $W$ within angle $\theta/2$ of the real line. This gives $|\Im W|\le D<0.0104$, also true if $W=0$.

Let $P_0=\epsilon_0$, $P_8=\epsilon_8$. Pair indices $j,16-j$ for $1\le j\le7$. Define ternary digits
$$
X_j=P_0(\epsilon_j-\epsilon_{16-j})/2,\qquad
Y_{8-j}=P_8(\epsilon_j+\epsilon_{16-j})/2 .
$$
Exactly one of $X_j,Y_{8-j}$ is nonzero. Then $P_0\Re W$ and $P_8\Im W$ equal $1+\sum_{j=1}^7 2d_j\cos(j\theta)$ with $d=X,Y$ respectively. Define
$$
H(d)=10000+(19616,18478,16629,14142,11111,7654,3902)\cdot d .
$$
Each of the seven weights differs from $20000\cos(j\theta)$ by less than 1. Thus $|H(Y)|\le111$ and $|H(X)|\le1077$. The complete small table is

| $Y$ | $H(Y)$ | smallest $\lvert H(X)\rvert$ | second smallest |
|---|---:|---:|---:|
| `--+00++` | 91 | 7513 | 12487 |
| `-0+-+0-` | 80 | 824 | 16132 |
| `0-0-+++` | 47 | 2791 | 5013 |
| `+-00-00` | 27 | 2841 | 5831 |

To reproduce it, enumerate the $3^7$ possible $Y$ in lexicographic order $-,0,+$ and skip those with $|H(Y)|>111$. At each retained row set $X_j=0$ where $Y_{8-j}\ne0$, try both signs elsewhere and sort the absolute scores. The sole passing pair has $X=$ `0-000+0` and $Y=$ `-0+-+0-`. Recover $\epsilon_j=P_0X_j+P_8Y_{8-j}$ and $\epsilon_{16-j}=-P_0X_j+P_8Y_{8-j}$. For $(P_0,P_8)=(+,+),(+,-),(-,+),(-,-)$ these are respectively shifts $8,7,23,24$ of $\epsilon^*$. Thus we can reindex at $\epsilon^*$ without any assumption of reflection symmetry.

## 5. Equality from one real projection

After that reindexing rotate $q_0$ to the positive real axis again. Use $b=b^*$ and set
$$
B=\sum_{i=1}^{15}a_i,\qquad
h_i=\phi_i-\psi_i=\sum_{k=0}^{i-1} E_k-S/2 \quad(1\le i\le15).
$$
Thus $|h_i|\le S/2$ and $h_{j+1}-h_j=E_j$. Define
$$
G_j(v)=\sum_{i=j+1}^{15} b_i\cos(\psi_i+v),\qquad 1\le j\le14 .
$$
Two loose bounds suffice. Directly from the candidate angles,
$$
\max_{1\le i\le15} b_i\cos\psi_i < 0.832,\qquad
\max_{1\le j\le14}\left|\sum_{i=j+1}^{15} b_i\sin\psi_i\right| < 0.5 .
$$
For $|v|\le S/2$, the 1-Lipschitz bounds for sine and cosine therefore give $b_i\cos(\psi_i+v)<0.84$ and $|G'_j(v)|\le0.5+14S/2<0.52$. Section 7 describes the rational checks.

At a common offset $h_1$, the contribution of the 15 reference unit points to the real projection is $-R\cos h_1$, by their exact closure. Apply each successive change of offset to the remaining tail. The real part of (1) is exactly
$$
\begin{aligned}
0={}&1-a_0-R\cos h_1
+\sum_{j=1}^{14}\big[G_j(h_{j+1})-G_j(h_j)\big]\\
&-\sum_{i=1}^{15}b_i a_i\cos(\psi_i+h_i).
\end{aligned}
$$
The middle sum is at least $-0.52\sum_{j=1}^{14}E_j\ge-0.52\cdot0.22 B$ by (5), since each off-axis deficit occurs at most twice. Neither step 0 nor step 15 enters this estimate, so it costs nothing proportional to $a_0$. By (4), $A_*-a_0\ge B$. Hence
$$
0\ \ge\ A_*-a_0-(0.84+0.52\cdot0.22)B
\ \ge\ 0.0456B .
$$
It follows that $B=0$. The same inequality then gives $a_0=A_*$. Equation (3) determines every angle uniquely in $(0,\pi)$, so the entire list is $Q^*$, and sorting its signed steps as in Section 1 recovers $A_{16}$ up to congruence.

## 6. Global conclusion

If the original perimeter exceeded $L_*$, the normalization in Section 3 would have made the diameter strictly less than one. Section 5 forces the normalized polygon to have diameter one. This contradiction excludes any improvement. The exact candidate attains the bound, and the argument at equal side proves uniqueness.

## 7. Arithmetic and reproducibility

Run `python3 -I -S verify.py` and compare with [the recorded output](arithmetic.txt). The checker reads no data files. The following instructions also specify the finite bounds independently of its implementation.

* With $a=1-(2c-1)(8c^3-4c)$ and $b=64c^6-80c^4+24c^2-1$, expansion gives $P(c)=4(1-c^2)a(a+b)+2c-1$. Write $P=\sum p_i c^i$. For $1\le j\le12$, $\sum_{i\ge j}p_i\binom ij(49/50)^{i-j}>0$. Thus $P$ is strictly increasing for $c\ge0.98$. Its values at $0.9808,0.9809$ have signs $-,+$. Integer bisection and $L_*^2=512(1-c_*)$ give an enclosure of width $10^{-90}$.
* For each sine or cosine use the Taylor polynomial at zero through degree 32 with error at most $|x|^{33}/33!$. Enclose $\pi$ by the sine signs at $3.14159265,3.14159266$, using $3<\pi<4$. This also gives $\cos(\pi/16)>0.98$. Enclose $t$ by comparing cosines at the endpoints in (2) with the isolated root.
* For the seven integer weights and the reference vector components $(\sin((8-i)t),\cos((8-i)t))$, evaluate at the lower parameter endpoint and enlarge by the absolute multiplier times the parameter width. Sum interval endpoints with the appropriate signs. This gives (2) and the two bounds in Section 5. All remaining scalar comparisons are rational substitutions. The checker also repeats the sign test directly on all $2^{16}$ words without choosing a favorable cut.

## 8. Formal verification

The [expanded theorem](lean/Statement.lean) gives the polynomial, coordinates, hypotheses and conclusion in one place. [A16.reinhardt16](lean/Vertices.lean) states optimality and uniqueness in shorter form. A16.greatest_perimeter states the maximum-value corollary. After reversing the indexing if necessary, each directed edge must have all vertices in its closed left half-plane. Every convex polygon in boundary order satisfies this condition. To obtain ordered edge angles, cut at a vertex farthest from the origin. All rays from that vertex to the others lie in an open semicircle. Both incident directions at each other vertex lie in the closed half-turn starting at its ray. The support determinant orders the two, with exact backtracking ruled out by distinctness and equal lengths. [Support.lean](lean/Support.lean) proves these implications, including ties.

The formal argument uses projection variation to bound the difference vertices. It derives the strip estimate by telescoping tangent projections and proves (4) by an algebraic secant inequality. It then proves sign selection and projection rigidity. [BinganeAudet.lean](lean/BinganeAudet.lean) gives the coordinate list and verifies the 16 edge correspondences. [Strict.lean](lean/Strict.lean) proves strict support. The equality conclusion supplies a cyclic shift, optional reversal of indexing, a rotation and a translation matching all vertices pointwise.

Run from this directory with Lean 4.37.0-rc2 and Python 3 available.

```sh
python3 -I -S verify.py
bash lean/replay.sh
```

The second command checks the [compressed proof export](lean/reinhardt16.ndjson.gz), including its dependencies. It needs no Mathlib installation. All 23 modules [rebuilt from source](lean/build.txt) and the resulting export was byte-for-byte identical to the one [accepted by six checkers](lean/replay.txt) using `bash lean/replay.sh --all`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. [Rebuild instructions and verification records](lean/README.md) give the toolchain, source map and additional checkers. The Lean proof has no dependency on the Python computations, numerical JSON, or any local-maximality theorem.

## Literature and scope

[Bingane and Audet](https://arxiv.org/abs/2105.10618) constructed the example. [Ayala Hoffmann and Ayala Coppola, 17 November, Theorem 6.3](https://arxiv.org/html/2611.23066v1#S6.SS6) proved strict **local** maximality. [Guo and Luo, v2](https://arxiv.org/abs/2608.08001v2) address the unrestricted perimeter problem. Their saturation conclusion cannot be imposed here, as $R<1$.

The proof builds on an earlier exploratory polar reduction from this project. It replaces numerical screens with the total-deficit estimate, the short sign test and the final closure argument. No claim of priority is made.

## Contributions

Zhonghan Wang led the research, set its direction and specified the verification requirements. He takes responsibility for the paper. OpenAI Codex contributed to the development of the proof from an exploratory polar reduction, produced the Lean formalization and verification scripts, and drafted the manuscript. This is a computational research preprint. It has not been peer reviewed.
