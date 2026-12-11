# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Negative-line count pairs of polar four-qubit linear doilies

## Original statement

    Which unordered pairs of negative-line counts occur for a linear four-qubit doily and its polar partner? Let $n(U)$ be the number of negative lines in the doily of $U$. Record the counts as the ordered pair $(\min(n(U),n(U^\perp)),\max(n(U),n(U^\perp)))$ so that an equal-count pair retains both entries.
    
    The proposed complete list for the Lean target is
    $$\{(3,3),(3,5),(3,7),(3,11),(5,5),(5,7),(7,7),(7,9),(9,9)\}.$$
    Prove that a pair of natural numbers occurs in this representation if and only if it belongs to the list.

## Source or original work

    Axel Muller, Metod Saniga, Alain Giorgetti, Henri de Boutray, Frédéric Holweck pose the question in Multi-qubit doilies: Enumeration for all ranks and classification for ranks four and five, in the first substantive paragraph of Section Six, Conclusion. The question about negative-line counts is on page twenty of the second arXiv version.

## Definitions and assumptions

    Let $V=(\mathbb F_2^2)^4$. For $u=((x_j,z_j))_{j=1}^4$ and $v=((y_j,t_j))_{j=1}^4$, use the symplectic form
    $$B(u,v)=\sum_{j=1}^4(x_jt_j+z_jy_j).$$
    A linear four-qubit doily is represented by a four-dimensional subspace $U\le V$ on which the restricted form is nondegenerate. Its points are the nonzero vectors of $U$. Its polar partner is the linear doily represented by the orthogonal complement
    $$U^\perp=\{v\in V:B(v,u)=0\text{ for all }u\in U\}.$$
    
    Assign the single-qubit matrices $I,X,Z,Y$ to the binary labels $(0,0),(1,0),(0,1),(1,1)$, respectively. Here $I$ is the two-dimensional identity, $X$ and $Z$ are the standard Pauli matrices, and $Y=iXZ$. Let $P(u)$ be the tensor product of the four matrices assigned to $u$, in qubit order. For distinct nonzero $u,v\in U$ with $B(u,v)=0$, the unordered triple $\{u,v,u+v\}$ is a line of the doily. Count each triple once. It is negative if the ordinary matrix product $P(u)P(v)P(u+v)$ is $-I_{16}$.
