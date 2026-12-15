# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The complete-host lower bound for disjoint copies in asymmetric Ramsey graphs

## Original statement

    Let $G$ be a finite simple graph with at least one vertex, let $H$ and $F$ be finite simple graphs, and let $m,n\ge 1$ be integers. If $F\to(mG,nH)$, must $F$ contain at least $\left\lfloor r(mG,nH)/|V(G)|\right\rfloor$ pairwise vertex-disjoint copies of $G$?

## Source or original work

    S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, Ramsey-minimal graphs for multiple copies, Indagationes Mathematicae 40 (1978), 187–195, also published as Proceedings 81(2), DOI 10.1016/1385-7258(78)90036-7. Printed p. 192, opening paragraph of “Multiple Copies”, the sentence beginning “It is plausible”.

## Definitions and assumptions

    The graphs $mG$ and $nH$ are the vertex-disjoint unions of the indicated numbers of copies. The notation $F\to(A,B)$ means that every red–blue edge coloring of $F$ contains a red copy of $A$ or a blue copy of $B$. The ordinary Ramsey number $r(A,B)$ is the least integer $N$ with $K_N\to(A,B)$, where $K_N$ is the complete graph on $N$ vertices. Copies are ordinary subgraphs. The copies counted in the conclusion are taken in $F$ itself.

## Source attribution

Authors: S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau, R. H. Schelp

Location: Printed p. 192, Multiple Copies, opening paragraph and the complete-host lower bound proposed there.

Burr, Erdős, Faudree, Rousseau and Schelp proposed the bound on p. 192 and proved weaker bounds on p. 193. Setting the targets to an edge and a three-leaf star gives a counterexample, using the single-star coloring observation from p. 188.

Previous manuscript commit: `6059a70489bfca36cea7fde84b40ed869602859c`

## 中文题名

非对角 Ramsey 图中顶点不交副本的完全图下界

## 中文题面

设 $G$ 是至少有一个顶点的有限简单图，$H$ 和 $F$ 是有限简单图，$m,n\ge 1$ 为整数。若 $F\to(mG,nH)$，则 $F$ 是否必然包含至少 $\left\lfloor r(mG,nH)/|V(G)|\right\rfloor$ 个两两顶点不交的 $G$ 副本？

## 中文假设

$mG$ 和 $nH$ 分别为指定数目副本的顶点不交并。$F\to(A,B)$ 表示任意将 $F$ 的边染成红、蓝两色，必有红色的 $A$ 副本或蓝色的 $B$ 副本。普通 Ramsey 数 $r(A,B)$ 是最小的整数 $N$，使 $K_N\to(A,B)$ 成立，其中 $K_N$ 是 $N$ 个顶点的完全图。副本按普通子图计算。结论在整个 $F$ 中计数。

## 中文来源说明

S. A. Burr、P. Erdős、R. J. Faudree、C. C. Rousseau、R. H. Schelp，《Ramsey-minimal graphs for multiple copies》，Indagationes Mathematicae 40（1978），187–195 页，Proceedings 81(2)，DOI 10.1016/1385-7258(78)90036-7。 印本第 192 页 Multiple Copies 节首段，自 “It is plausible” 开始的一句。

## Mathematical value

The target makes the exact lower bound asserted for the first graph testable over all finite hosts and allows a concrete counterexample to settle the statement.

## 中文价值说明

冻结目标明确断言对任意有限宿主中第一种图的副本数下界，允许用一个固定反例否证。
