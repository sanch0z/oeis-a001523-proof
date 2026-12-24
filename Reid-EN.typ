#import "layout.typ": *
#show: layout.with("Counting weakly unimodal compositions", "en")

A composition of $n$ is an ordered list of positive integers with sum $n$. We count the empty list once at $n=0$. Let $A(n)$ count compositions that weakly increase and then weakly decrease. Either side may be empty, and a plateau is allowed. Let $B(n)$ count compositions $(x_1, dots, x_s)$ satisfying $x_i >= x_(i+2)$ whenever $i+2 <= s$.

*Theorem (conjecture of Chaz Reid).* For every integer $n >= 2$,
#boxeq[$ A(n) - A(n-1) = B(n-1). $]

This is the formula in OEIS A001523 involving A342528. We give two bijections. Both start with ordered pairs of partitions.

= 1. Two encodings

A partition is a weakly decreasing list of positive integers. Write $h(P)$ for its largest part, with $h(emptyset)=0$. The weight of $(R,L)$ is the sum of all its parts. Let $d=h(R)-h(L)$, an integer that can have either sign.

*Unimodal compositions.* For positive weight, cut immediately before the first maximum. Read the suffix as $R$ and the reversed prefix as $L$. Both are partitions and $d>0$. Conversely, reversing $L$ and appending $R$ produces a unimodal composition. Since all entries of $L$ are strictly below the first part of $R$, the cut is recovered uniquely. Thus $A(n)$ counts pairs of weight $n$ with $d>0$ for $n>0$.

*Distance-two inequalities.* Read the odd and even positions separately. The two partitions have lengths differing by zero or one, with the odd list at least as long. Interleaving recovers the composition uniquely. Conjugate each Ferrers diagram, exchanging rows and columns. This involution preserves weight and turns length into largest part. Thus $B(n)$ counts the pairs of weight $n$ with $d in {0,1}$.

#align(center)[
  $ (3,3,2,2,2,1,1) arrow.r ((3,2,2,1),(3,2,1)) arrow.r ((4,3,1),(3,2,1)) $
]

= 2. A direct bijection

Put $m=n-1 >= 1$. For a pair of weight $m+1$ with $d>0$, write $r=h(R)$.

*Unique maximum.* If $r$ occurs just once in $R$, lower it by one. Here $r>=2$, since a unique maximum of one would force weight one. The result has weight $m$ and $d>=0$. Conversely, for any such pair, $R$ is nonempty because $m>0$. Increasing its first part by one creates a unique maximum and inverts the operation.

#pagebreak()
*Repeated maximum.* If $R$ has at least two copies of $r$, remove one and prepend $r-1$ to $L$, omitting a zero. The remaining $R$ still starts with $r$, and the new maximum of $L$ is $r-1$ since its old maximum was smaller than $r$. Hence the image has $d=1$.

Conversely, from a pair with $d=1$, remove the first part of $L$, increase it by one and prepend it to $R$. If $L$ is empty, prepend a one to $R$ and leave $L$ empty. The new first part of $R$ equals its previous maximum, so this recovers precisely the repeated case.

The unique case contributes $A(m)$ plus the number of pairs with $d=0$. The repeated case contributes the number with $d=1$. The two cases label their images separately, even when the underlying pair is the same. Adding gives $A(m+1)=A(m)+B(m)$. $square$

*Example.* The composition $(1,2,4,4,3,1)$ yields $((4,4,3,1),(2,1))$. The repeated case gives $((4,3,1),(3,2,1))$. Conjugating and interleaving gives $(3,3,2,2,2,1,1)$ of weight 14, one less than the original.

= 3. A second proof with a free parameter

Let $C_(t)(m)$ count pairs of weight $m$ with $d>=t$. For $m>=0$ and $k>=1$,
#boxeq[$ C_(k)(m+k) = C_(-k)(m). $]

Write $R=(r,R')$, where $r>=h(L)+k$. Send $(R,L)$ to $((r-k,L),R')$, omitting a leading zero. The new first partition has maximum $r-k$ and $h(R')<=r$. The image therefore has $d>=-k$. For the inverse, write the target as $(P,Q)$ and take $p=h(P)$. Send it to $((p+k,Q), P')$, where $P'$ is the tail of $P$ or empty if $P$ is empty. The bound $h(Q)<=p+k$ makes the first list a partition, and $h(P')<=p$ gives the required gap. The maps undo one another, including when $p=0$.

For $k=1$ and $m>=1$, the right side counts $d>0$, $d=0$ and $d=-1$. Swapping the two lists changes $-1$ to $1$, giving $A(m)+B(m)$ as claimed. $square$

= Verification and sources

#text(size:9.8pt)[The accompanying `Reid.lean` checks both proofs in Lean 4.19.0 with `Std`. The main results are `Reid.reid` and `Reid.reid_via_shift`. This note and code were prepared with ChatGPT. No claim of priority is made.]

#refs
