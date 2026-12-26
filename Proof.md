# Reconstructing words from subsequences with fixed letter counts

## The question and the answer

How much of a string must survive deletion for the set of possible results to determine the original? Fix two letters $a,b$. Take a word with $k$ copies of $a$ and $h$ copies of $b$. Retain exactly $m$ of the first letter and $n$ of the second, always in their original order. The **deck** $D_{m,n}(w)$ is the set of distinct words obtained this way. We are told the original counts. Every word in the deck is listed just once.

**Theorem 1.** Suppose $k,h\ge1$, $0\le m\le k$ and $0\le n\le h$. The map $w\mapsto D_{m,n}(w)$ is injective on this entire class if and only if at least one of the following holds.
$$
\begin{aligned}
 k&<2m &\text{and}\qquad h&<2n,\\
 k&\le 2m &\text{and}\qquad n&=h,\\
 h&\le 2n &\text{and}\qquad m&=k.
\end{aligned}
$$

**Conjecture 24.** Set $h=k$ and $m=n=\lfloor k/2\rfloor+1$ for $k\ge1$. The retained length is $k+1$ for odd $k$ and $k+2$ for even $k$. The first line proves precisely the reconstruction asked for in [Day, Fleischmann, Manea and Nowotka, Section 5](https://arxiv.org/pdf/1904.09125#page=23) ([DLT 2019](https://doi.org/10.1007/978-3-030-24886-4_20)). Proposition 25 there establishes a case with at most two blocks of one letter. The threshold here is sharp. For any smaller equal quotas, both $(ab)^k$ and $(ba)^k$ contain every candidate, by taking at most one letter per pair. If $k=0$, the original is empty.

## 1. Comparing the order of two letters

Let $a_i$ and $b_j$ denote the $i$-th $a$ and $j$-th $b$, numbered from one. The table $W(i,j)$ says that $a_i$ occurs before $b_j$ in $w$. A true entry stays true on moving up or right. A false entry stays false on moving down or left. The table fixes every comparison between different letters. Comparisons between occurrences of the same letter are fixed by their indices. Thus the whole word is determined.

**Deletion.** Selecting occurrences keeps the rows and columns with those indices, in order. Conversely any choice of $m$ rows and $n$ columns comes from this selection. In particular, if words $w,v$ have the same deck, each selected table of $W$ can be reproduced in $V$ and conversely.

An equivalent fact is useful. Any test word containing at most $m$ copies of $a$ and at most $n$ copies of $b$ occurs as a subsequence exactly when it occurs in a deck member. Given an occurrence, add unused positions of each letter until both quotas are met. The reverse implication follows by composing deletions.

**Visible corners.** Suppose the two decks agree. Testing $a^i b^{h-j+1}$ determines $W(i,j)$ whenever $i\le m$ and $j>h-n$. Indeed the earliest possible end of the first block is $a_i$ and the latest possible beginning of the second is $b_j$. The test $b^j a^{k-i+1}$ determines the complementary comparison whenever $j\le n$ and $i>k-m$.

If $n=h$ and $k\le2m$, these two regions cover the table. The same applies with letters interchanged. This proves sufficiency in the boundary cases.

**The remaining cells.** Assume $k<2m$ and $h<2n$. Any disagreement must now be low, with $i\le k-m$ and $j\le h-n$, or high, with $i>m$ and $j>n$. Call a disagreement positive if $W(i,j)$ is true and $V(i,j)$ false. If there is any disagreement, we can arrange a low positive one. Reverse both words if the cell is high, taking it to $(k+1-i,h+1-j)$ and reversing its sign. Exchange the words if necessary. Reversal acts bijectively on decks.

## 2. A rectangle and a four-block test

Choose a low positive cell $(i,j)$ maximizing $i+j$. If there is a high positive cell, take one $(I,J)$ minimizing $I+J$. Otherwise put $(I,J)=(k+1,h+1)$. In either case $i<m<I$ and $j<n<J$.

The rectangle $i\le u<I$, $j\le z<J$ has **no positive discrepancy except $(i,j)$**. Any other low positive cell would have larger sum. Any high positive cell inside would have smaller sum than the high cell chosen, or contradict its absence. In particular a false entry in $V$ anywhere else in this rectangle must be false in $W$.

Set $s=i+I-m$ and $t=j+J-n$. Then $i<s<I$ and $j<t<J$. We will force the entry $(s,t)$ to be both true and false.

**Horizontal step.** For $0\le r\le J-n$ we claim that $b_{j+r}$ precedes $a_s$ in both words. At $r=0$ this holds in $v$ since $b_j$ precedes $a_i$. It transfers to $w$ by the rectangle property.

Assume the claim at $r-1$ for $1\le r\le J-n$. Use the test
$$
 a^i\,b^r\,a^{m-i}\,b^{h-J+1}.
$$
The $a$-count is $m$. The $b$-count is at most $h+1-n\le n$. In $w$ take the first $i$ copies of $a$, then $b_j$ through $b_{j+r-1}$, then $a_s$ through $a_{I-1}$, then $b_J$ through $b_h$. The induction hypothesis orders the two middle blocks. The two positive cells order the blocks at the ends. In the case $(I,J)=(k+1,h+1)$ the last block is empty and the third ends at $a_k$.

The same test must occur in $v$. Its initial $a$-block ends after $b_j$, so the first $b$-block ends at or after $b_{j+r}$. The third block ends before $a_I$ because the last block begins no later than $b_J$, which precedes $a_I$ in $v$. For the empty last block the bound is automatic. Thus the third block starts no later than $a_{I-1-(m-i)+1}=a_s$. This proves the claim for $v$. Since $j+r\le t<J$, the rectangle property gives the claim for $w$ as well.

**Vertical step.** Interchange the letters and simultaneously exchange the two words. Positive discrepancies transpose and the extremal choices remain valid. The same argument forces $a_{i+I-m}$ to precede $b_{j+J-n}$ in both words. This contradicts the horizontal step at $r=J-n$, completing sufficiency.

## 3. The exact boundary and larger alphabets

**Collisions.** Suppose $k>2m$, or $k=2m$ and $n<h$. Consider the two words $w_x,w_{x+1}$, where
$$
 w_z=a^z b a^{k-z} b^{h-1},\qquad
 x=\begin{cases}m& k>2m,\\ m-1& k=2m.\end{cases}
$$
If $n=0$ the only result is $a^m$. Otherwise every result is $a^u b a^{m-u}b^{n-1}$ for some $0\le u\le m$. Both originals can realize every $u<m$ by using the first $b$. Both have at least $m-1$ initial copies and at least $m$ later copies of $a$. For $u=m$ use the first $b$ when $k>2m$, or skip it when $k=2m$ and $n<h$. This proves equality of their decks. Exchanging the letters covers all remaining failures of Theorem 1.

**Theorem 2.** For a fixed composition over any finite alphabet and a fixed retention count for each letter, reconstruction of every word is possible exactly when each pair of present letters satisfies Theorem 1. For fewer than two present letters the claim is vacuous.

Project each observed word onto a pair of letters by deleting all other letters. The resulting set equals the deck of the two-letter projection of the original. Indeed any selected positions of that pair can be supplemented with the prescribed numbers of every other letter. Theorem 1 now recovers all pairwise projections, fixing the order of every two indexed occurrences. Conversely, for a failing pair, append the same fixed word on all other letters to the two colliding words above. Every selection splits uniquely at the boundary between the alphabets. The full decks agree.

**Short witnesses.** The proof also shows that any two distinct originals in the injective region can be separated by a subsequence with at most four constant-letter blocks, using at most the prescribed quotas. Only the visible-corner tests and the four-block tests are used. Reversing and exchanging letters preserve the number of blocks. This gives a polynomial-sized family of yes-or-no questions even when the deck itself is exponentially large.

## 4. A single indispensable subsequence

Here is a sharpness example for the short-witness observation. For every $m\ge2$ put $k=2m-1$. There are two words with $k$ copies of each letter whose decks at quotas $(m,m)$ differ by **exactly one word**. The exceptional word has four runs. Every test with at most $m$ copies of each letter and total length below $2m$ gives the same answer on both originals.

For $z=m-2,m-1$ write
$
 w_z=a^z b\,a^{k-1-z} b^{k-1-z}\,a b^z .
$
Mark the single $b$ immediately after the prefix $a^z$ and the single $a$ immediately before the suffix $b^z$. For $0\le i,j\le m-1$ put
$
 T_{ij}=a^i b\,a^{m-1-i} b^{m-1-j}\,a b^j .
$
The $T_{ij}$ are distinct, since $i$ counts the initial copies of $a$ and $j$ the final copies of $b$. Each contains a $b$ before an $a$.

**Selecting both marks** gives exactly the square $0\le i,j\le z$ of these words. The central runs each have at least $m-1$ positions. **Selecting neither** gives $a^m b^m$ since $k-1\ge m$.

**Selecting just the marked $b$** gives $a^i b a^{m-i}b^{m-1}=T_{i,m-1}$ with $i\le z$ and $m-i\le k-1-z$. The other single-mark choice gives the transposed indices by reversing the word and exchanging letters. At $z=m-1$ these results are already in the square. At $z=m-2$ they add its two missing edges up to but excluding the corner. Consequently
$
 D_{m,m}(w_{m-1})\setminus D_{m,m}(w_{m-2})
 =\{T_{m-1,m-1}\}=\{a^{m-1}ba b^{m-1}\}.
$
The two deck sizes are $m^2+1$ and $m^2$ respectively.

Every one-letter deletion of the exceptional word occurs in the smaller deck as a subsequence. Deleting a central letter gives a subsequence of $a^m b^m$. Deleting an initial $a$ gives a subsequence of $T_{m-2,m-1}$, and deleting a final $b$ works by symmetry. Thus every shorter permitted test agrees by extension to the full quota.

For $m=2$ the two originals are $baabba$ and $ababab$. Only $abab$ distinguishes them at quotas $(2,2)$.

## 5. Formalization and checks

**Representation.** The Lean proof uses ordinary lists. The predicate $u<+w$ in Lean is the standard subsequence relation List.Sublist. The two counts in a binary list fix its length. In the table model, an increasing choice $f$ of $m$ indices in $1,\ldots,k$ has nondecreasing offsets $f(i)-i$ between zero and $k-m$. These bounds and monotonicity are the definition of Pick.

For each word, ordered proves monotonicity of the table. The converse uniqueness statement is unique_word. The two implications sub_to_minor and minor_to_sub prove the exact relationship between subsequences and table selection. Values of tables outside the active rectangle are immaterial.

**Inside the rectangle.** The Lean proof uses the full quota for each test. The rows are $1,\ldots,i$ followed by $s,\ldots,I-1$. To see explicitly how to pad the columns, set
$$
 \ell=\min(j,J+n-h-r),\qquad d=\ell+r-1 .
$$
The index at rank $x$ is $x+j-\ell$ for $x\le d$ and $x+h-n$ thereafter. The offsets are legal since $r\le J-n$, $2n>h$ and $j\le h-n<n$. The first required block starts at rank $\ell$. When the last block is present it begins at rank $J+n-h>d$. The lemma columns verifies these bounds. The lemmas advance, push and impossible implement the transfer, induction and transposition.

**Scope.** The formal statements day24, recover and exact_threshold prove the conjecture, the strict-majority extension and the full binary classification. The theorem many_letters proves pairwise sufficiency for lists over any type with decidable equality. Necessity beyond two letters, the short-witness observation and Section 4 are separate written arguments. The independent tests compare literal deletion to table selection, check injectivity and verify explicit collisions. Finite enumeration is separate from the proof.

**Status.** @Fierthraix, MIT. OpenAI Codex developed the argument, Lean proof and exposition. This is a research draft without human peer review. Priority has not been verified.
