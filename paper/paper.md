# Every decomposable subcubic graph has a locally irregular edge-colouring with three colours

So-Zes

**Abstract.** A finite simple graph is decomposable if its edges can be coloured so that adjacent vertices in each colour class have different degrees in that class. We prove that three colours suffice for every decomposable graph of maximum degree at most three. We choose independent cubic vertices whose deletion leaves a connected graph of vertex-disjoint cycles and bridges. A state at an end of an edge records its colour and its multiplicity there. Two finite families of relations on nine states suffice to extend colourings along paths of arbitrary length. They close a cycle or join three paths simultaneously. We describe the exceptional choices of root, the finite checks and the assembly of the resulting colouring. A Lean formalization proves the statement for every finite vertex type.

## 1. Introduction

**Definition 1.1.** All graphs here are finite, undirected and simple. Write $d_i(v)$ for the number of edges of colour $i$ at $v$. A graph is *locally irregular* if the ends of each edge have different degrees. An edge-colouring is *locally irregular*, or *separating*, if every colour class is locally irregular. Equivalently, each edge $uv$ of colour $i$ must satisfy

$$
d_i(u)\ne d_i(v).
$$

Incident edges may have the same colour. An empty class satisfies the condition. A graph is *decomposable* if it admits a separating colouring with some finite palette, and *subcubic* if every vertex has degree at most three. A two-edge path works in one colour, with degree two at its centre and one at its ends. A component consisting of a single edge precludes decomposability, since its two colour degrees would both be one.

Baudon, Bensmail, Przybyło and Woźniak conjectured that three colours suffice for every decomposable graph. They also proved a bound of two for cubic bipartite graphs [BBPW15]. The general upper bound of 328 in [BMT17] was improved to 220 in [LPS18]. A bound of 18 is given in [LMSS26].

Sedlar and Škrekovski found a decomposable cactus needing four colours. It has ten vertices and maximum degree five. They proved the three-colour bound for decomposable unicyclic graphs and cacti with vertex-disjoint cycles [SS21]. Their subsequent work shows that the example is the only decomposable cactus needing more than three colours. The revised conjecture asserts the three-colour bound for every connected decomposable graph other than this one [SS22]. Since that graph has maximum degree five, Theorem 1.2 settles the revised conjecture for graphs of maximum degree at most three.

For decomposable subcubic graphs, Baudon, Bensmail, Hocquard, Senhaji and Sopena proved a five-colour bound, and a four-colour bound when the maximum average degree is less than $12/5$ [BBHSS18]. Lužar, Przybyło and Soták proved the four-colour bound for all of them [LPS18]. Lužar, Maceková, Rindošová, Soták, Sroková and Štorgel formulated the three-colour assertion as Conjecture 6.1 of the arXiv version of [LMRSSS23]. They proved it for decomposable claw-free graphs of maximum degree three, for all cycle permutation graphs and for all generalized Petersen graphs. We prove the following statement.

**Theorem 1.2.** Every decomposable subcubic graph has a locally irregular edge-colouring with at most three colours.

A public issue [SC888] reports independent partial results obtained with AI systems, including the subcubic case without a $K_4$ minor and all subdivisions of simple bipartite cubic graphs. It describes the general subcubic and cubic cases as open. The present proof was found without access to that issue.

## 2. Overview

Removing the bridges of a connected graph partitions its vertices into components, which we call bags. We first choose an independent set $I$ of cubic vertices so that $J=G-I$ is connected and every bag of $J$ is a point or a cycle. The case in which we can take $I$ empty admits a direct compression of the given palette. With $I$ nonempty, we can construct the colouring using the shape of $J$.

Think of a centre in $I$ as offering three red spokes. At its end of each spoke the red degree is three. At the other end there must be room for a colour different from red. Each bag must also respect its neighbouring bags across the bridges. For that purpose a subtree offers the same multiplicity in either of two ordinary colours. A cycle of length at least four can close around these offers. Certain triangles can close as well.

If every cycle bag is a triangle without a spoke, we allow one centre $w$ to take other colours. Its three distinct neighbours give three routes between $w$ and one junction in the tree of bags. The junction can itself be a triangle. The figure shows the contracted bags, with a path standing for any number of intervening bags.

```text
                          path
                     +-------------+
                     |             |
    restored centre  w----path-----X  junction (point or triangle)
                     |             |
                     +-------------+
                          path
```

Branches off the three routes are dealt with first. Their offers leave a finite relation between the two ends of each path. Checking the three relations together supplies compatible colours at $w$ and at the junction. A separate two-colour calculation handles a complement consisting of a single cycle.

## 3. Reduction of the palette

**Lemma 3.1 (palette and component reduction).** It suffices to convert a separating four-colouring into a separating three-colouring on each connected subcubic graph.

*Proof.* First extend the proposed conversion to arbitrary graphs with a separating four-colouring. Restrict it to each connected component. Every neighbour of a vertex is in its component, so restriction preserves all ordinary degrees and all colour degrees. Use the same three colour names on every component when combining the answers. An isolated vertex imposes no condition. On the empty graph the empty edge-colouring works.

Now induct on the size $k$ of the original palette, for all subcubic graphs. If $k\le3$, embed the colours into the three-element palette. Otherwise delete all edges of the last colour. The smaller palette still separates the remaining graph, since the other colour classes retain all their edges. By induction recolour it with three colours. Add the deleted class in a fresh fourth colour. Its degrees are exactly its old degrees, and the first three classes keep their new degrees. Apply the four-to-three conversion just established. This argument also permits unused colours. ∎

**Lemma 3.2 (degree-two comparisons).** On a graph of maximum degree two, arbitrary vertex labels can be replaced by three labels preserving equality and inequality across every edge. Edge labels on such a graph can likewise be replaced by three labels preserving the partition into equal colours at every vertex.

*Proof.* Remove a vertex $z$ and, if it has two neighbours, join them if necessary. The new graph still has maximum degree two. By induction its labels preserve the old comparisons, including the comparison of those two neighbours. If $z$ previously agreed with a neighbour, give it that neighbour's new label. The comparison between the neighbours makes this choice work for both. Otherwise choose one of the three labels unused on its at most two neighbours. This includes the isolated-vertex case. For edge labels, apply this argument to the line graph, whose vertices are the edges and in which edges sharing an endpoint are adjacent. Each endpoint of an edge has at most one other incident edge, so the line graph also has maximum degree two. ∎

**Lemma 3.3 (a cubic shore).** A subcubic bipartite graph with every vertex of one shore $A$ cubic has a separating three-colouring.

*Proof.* Let $B$ be the other shore. Each $S\subseteq A$ sends $3|S|$ edges into $N(S)$, which receives at most $3|N(S)|$. Thus the vertices of $A$ have distinct representatives in $B$ among their neighbours. To see the matching assertion directly, take a maximum matching. From an unmatched vertex of $A$ follow alternately unmatched edges out of $A$ and matching edges back. A reached unmatched vertex of $B$ would give an augmenting path. Otherwise all neighbours of the reached set in $A$ are reached and matched back into that set, which also contains the unmatched starting vertex. This contradicts $|S|\le |N(S)|$.

At each matched vertex of $B$ delete its matching edge, and at each other nonisolated vertex of $B$ delete any one incident edge. In the resulting graph $K$, every vertex of $A$ has lost at least one edge, and every cubic vertex of $B$ retains exactly two. Label the edges of $K$ by their endpoints in $A$, then compress the labels by Lemma 3.2. At each $a\in A$ use its common new label on its entire original star, choosing arbitrarily if it has no edge in $K$. At a cubic vertex of $B$ the two retained edges had distinct labels because they came from distinct neighbours. Thus the degree of an edge in its colour is three on the $A$ side and at most two on the $B$ side. ∎

The formal proof handles this bipartition whenever it exists. The remaining construction applies without a bipartiteness assumption.

## 4. Choosing the centres

**Definition 4.1.** A connected graph here is nonempty and has a path between every two vertices. A *bridge* is an edge whose removal separates its endpoints. The *core* $K(H)$ is the spanning subgraph left by deleting all bridges of $H$. A *bag* is a connected component of $K(H)$, including a vertex isolated in the core. In a connected graph $G$, call $I$ *admissible* if it is an independent set of vertices of degree three in $G$ and $G-I$ is connected and nonempty. We call its elements *centres* and their incident edges *spokes*.

**Lemma 4.2 (deleting one centre).** If all three edges at a cubic vertex $u$ of a connected graph are nonbridges, then $G-u$ is connected.

*Proof.* Each component of $G-u$ contains a neighbour $v$ of $u$, by connectedness of $G$. Deleting $uv$ leaves a simple path from $u$ to $v$. Its first step is to a different neighbour in the same component as $v$. Thus each component contains at least two neighbours. The three neighbours of $u$ are distinct because degree counts neighbours in a simple graph. They cannot be partitioned into two or more sets of size at least two. ∎

**Lemma 4.3 (cactus complement).** In a connected subcubic graph one can take $I$ admissible with $K(G-I)$ of maximum degree at most two.

*Proof.* If $K(G)$ already has this bound, take $I=\varnothing$. Otherwise a vertex of degree three in $K(G)$ is cubic in $G$, with every incident edge a nonbridge. Its singleton is admissible by Lemma 4.2. There is therefore a nonempty admissible set. By finiteness choose such a set maximal under inclusion. Suppose that a vertex $v$ of $J=G-I$ has three neighbours in $K(J)$. They exhaust its neighbours even in $G$, so $v$ is cubic in $G$ and has no neighbour in $I$. All three incident edges in $J$ are nonbridges. Lemma 4.2 now applies to $J$, so $I\cup\lbrace v\rbrace$ would still be admissible. ∎

**Lemma 4.4 (empty centre set).** If $K(G)$ has maximum degree at most two, a separating four-colouring of a subcubic $G$ can be converted into a separating three-colouring.

*Proof.* On $K(G)$ apply Lemma 3.2 to the original edge colours. At each vertex extend the new labels on its core edges to labels on all incident edges, preserving exactly the equality classes of the original colours at that vertex. This is possible because the labels already assigned give an injection from the represented classes into three labels, and the entire star has at most three classes.

Regard the labels as residues modulo three. They agree across each core edge. To repair a bridge $uv$, add to all incidence labels on the $v$ side of the cut the label at $u$ minus the label at $v$ on that edge. This makes the two labels agree. Every other edge has both ends on the same side of this cut, so its difference is preserved. Do this for each bridge. All labels on any one star have undergone the same translation at each step. Its equality classes, and thus the multiplicity belonging to each individual incidence, are preserved. The common edge labels now give a separating colouring. ∎

**Lemma 4.5 (tree of bags).** For connected $J$, contracting the bags gives a tree. Each oriented tree edge lifts to exactly one oriented edge of $J$. If $K(J)$ has maximum degree two, every bag is a point or an induced cycle of length at least three.

*Proof.* An edge is a nonbridge exactly when there is a path between its ends avoiding it, equivalently when it is on a simple cycle. No edge of that cycle is a bridge, so every surviving edge is still on a cycle in the core. A bridge cannot have both ends in one bag. A second edge between the same two bags would give a route around the first through connected bags, as would a cycle in the quotient. The quotient is connected because $J$ is. These observations also give the asserted uniqueness with the orientation specified.

A nonsingleton bag has an edge, hence contains its cycle. Every vertex of this cycle already has two neighbours on it. The degree bound and connectedness leave no chord and no vertex of the bag off the cycle. We may number the vertices in cyclic order. The two cyclic neighbours are distinct even in length three. ∎

Hence $J$ is a cactus with vertex-disjoint cycles. We still have to colour its edges in the presence of the spokes. For the rest of the construction $I$ is nonempty. Each centre has three distinct neighbours in $J$ by simplicity and independence. In particular $J$ has at least three vertices and is connected. Every vertex of $J$ has a neighbour in $J$, hence at most two spokes. On a cycle it has at most one incidence besides its two cycle edges.

## 5. Local states and propagation

**Definition 5.1 (port).** Use colours $0,1,2$, with $0,1$ called ordinary and $2$ red. A *port* at an incidence of an edge is $(c,m)$, its colour and the **total** number $m\in\lbrace 1,2,3\rbrace$ of edges of that colour at this endpoint. There are nine ports. We say $p$ and $q$ *link*, written $D(p,q)$, when they have the same colour and different multiplicities. A *row* at a vertex lists one port for each neighbour. It is *counted* if the multiplicity of each entry equals the number of entries of its colour. The empty row is counted. For compact storage the index of $(c,m)$ is $3c+m-1$. Lean stores $m-1$, the number of *other* edges of colour $c$.

**Lemma 5.2 (assembly).** Counted rows at all vertices, linking across every edge, give a separating edge-colouring. For a tree of bags it suffices to check internal edges, spokes to the specified centre rows, and the single link above each tree edge.

*Proof.* Give $uv$ the common colour at its two incidences. The row at $u$ lists every neighbour exactly once, so the true colour degree there is its recorded multiplicity. The link gives the required inequality. Independence excludes edges between centres. Every remaining edge is internal to a bag, a spoke, or the unique lift of a tree edge by Lemma 4.5. ∎

**Definition 5.3 (sites and paths).** Consider a point with two path incidences carrying colours $a,b$. The third slot comes in five types. A binary slot refers to the response available at its *remote* end.

| Type | Third colour at the point | Condition at the point |
|---|---|---|
| $B$ (bare) | absent | none |
| $R$ (red spoke) | $2$ | the red multiplicity differs from $3$ |
| $U_d$, $d=1,2,3$ | choose $0$ or $1$ | the multiplicity of that colour differs from $d$ |

The local relation $T_s$ for a site of type $s$ contains $(p,q)$ if the two path ports are counted in the row consisting of $a,b$ and the permitted third colour, when present. Explicitly, choose $a,b$ and the third slot as in the table, count the occurrences of each colour in the row, discard it if the last column fails, and record the ports for $a,b$.

A triangle can also serve as a *tile* on a path. Its two path incidences are at two different vertices. The third vertex has an absent or binary slot, giving four triangle types. To form $T_s$ for such a tile, number the vertices $0,1,2$ modulo three. Choose the three internal edge colours $e_i$ on $i(i+1)$ and the allowed outer colours $o_i$, with $o_0=a$, $o_1=b$. Form the rows

$$
L_i=(e_{i-1},e_i,o_i)
$$

with an absent $o_i$ omitted. Discard any assignment for which the count of $e_i$ in $L_i$ equals its count in $L_{i+1}$, or the third slot fails its binary demand. Record the counted exterior ports at $0,1$. The same rule, retaining all three outer ports when all are present, defines the allowed rows of a triangular junction. A point junction has the counted row of its three colours.

For relations on the nine ports use Boolean composition $AB$, where $(p,q)\in AB$ means that some $x$ has $(p,x)\in A$ and $(x,q)\in B$. Put $A_s=DT_s$. For a word of tiles the relation between the ports at the two *outside* ends is

$$
W(\varnothing)=D,\qquad W(sw)=A_s W(w).
$$

Thus an empty word is a single direct edge. Each product first crosses an edge by a link and then passes through a counted tile. Its intermediate ports give actual local assignments when the choices are read back. Products preserve inclusion, so a certified subset of a word relation is sufficient. The point and triangle relations are symmetric by interchanging the two path slots (reflecting the triangle), and $D$ is symmetric. Reversing a word therefore transposes its endpoint relation.

**Lemma 5.4 (tree propagation).** Root a finite tree of bags, keeping fixed any monochromatic red centre rows. Suppose that, for every list of child multiplicities, each nonroot bag can choose one multiplicity $d$ on its parent edge attainable in **both** ordinary colours. For either choice its child edges must have ordinary colours and counts different from the offered child multiplicities. Suppose also that the root can meet every list of child offers. If the states used already satisfy their internal edges and fixed spokes, compatible states exist on the entire tree.

*Proof.* In a tree there is a unique simple path to the root. The predecessor on that path is the parent, and every edge joins a parent to a child. Process the bags in decreasing distance from the root. Each child has already found one multiplicity with a witness for either colour, so the hypothesis supplies the same kind of offer for its parent edge. At the root select an actual state. Proceed in increasing distance, using the parent's chosen colour to select the child's witness. The counts differ by the condition already enforced at the parent. Every edge is matched in this way. This also covers a tree with no children at the root when a root state is available. ∎

## 6. Finite local calculations

We give the local enumerations explicitly. Throughout this section a count in a displayed table is an actual multiplicity. A reader can perform the relation calculations with nine-bit rows. With ports numbered as in Definition 5.1, bit $j$ of row $i$ of $M$ represents $(i,j)\in M$. Row $i$ of $MN$ is the bitwise union of rows $j$ of $N$ for which row $i$ of $M$ contains $j$. A claimed inclusion is tested one row at a time. This rule both computes products and explains how to extract an intermediate port from any bit of the result. In Lean the implication is `Ports.productCheck_sound`.

**Lemma 6.1 (two closed child slots).** A point or triangle with a parent incidence and two child slots of types $B,R,U_1,U_2,U_3$ offers one parent multiplicity in both ordinary colours. The row links to every present child of the prescribed type.

*Proof.* For a point the table gives the offered multiplicity. Use the same order for the two child slots.

| Left / right | $B$ | $R$ | $U_1$ | $U_2$ | $U_3$ |
|---|---:|---:|---:|---:|---:|
| $B$ | 1 | 1 | 2 | 1 | 1 |
| $R$ | 1 | 1 | 2 | 1 | 1 |
| $U_1$ | 2 | 2 | 1 | 2 | 1 |
| $U_2$ | 1 | 1 | 2 | 3 | 2 |
| $U_3$ | 1 | 1 | 1 | 2 | 1 |

For a triangle every entry is $2$. Here is a direct procedure to check both tables. Fix the parent colour $c$. Enumerate the allowed colours in each child slot from Definition 5.3, including absence as one option. For a point, count in the single row $(c,o_1,o_2)$. For a triangle try the $3^3$ internal colour triples and use the rows $L_i$ with $o_0=c$. Require the stated parent count, the condition of each child type, and, in a triangle, unequal counts across each internal edge. Retain the first success. For instance, the point with children $U_2,U_2$ may give both the parent colour, yielding three occurrences. For a triangle with two missing children and parent colour $0$, the internal colours $(0,1,1)$ give count two at the parent and satisfy all three edges. Swapping $0$ and $1$ preserves each type and all counts. The check `Ports.caps_at_node` verifies $2\cdot5^2\cdot2=100$ local witnesses, including 50 internal triangle colour triples. Induction from the leaves now gives a response for every unmarked subtree made of such nodes. Missing and red leaves supply, respectively, no port and the fixed port $(2,3)$. ∎

**Lemma 6.2 (closing a cycle).** Let a cycle have a distinguished site $U_d$ and all other sites of the five point types. It can be coloured respecting all slots if its length is at least four. For length three this conclusion holds if $d\ne2$ or either other site is $R$.

*Proof.* Write $w$ for the other sites in cyclic order. We need two ports $p,q$ at the distinguished site with $(p,q)\in T_{U_d}$ and $(q,p)\in W(w)$. Reading the intermediate ports in order respects also the edge returning to the initial site.

Here are witnesses for the length-three assertion. Number the distinguished vertex $0$. An entry `abc/xyz` gives the colours of edges $01,12,20$ followed by the outer colours at $0,1,2$. A hyphen in a code denotes a missing slot. In the first column a digit $j$ means $U_j$. Interchanging the two other sites reflects the triangle. A blank entry indicates a case outside the assertion.

| Other sites | $d=1$ | $d=2$ | $d=3$ |
|---|---|---|---|
| $B,B$ | `001/1--` | | `001/1--` |
| $B,R$ | `001/1-2` | `002/1-2` | `001/1-2` |
| $B,1$ | `010/0-1` | | `010/1-1` |
| $B,2$ | `011/0-0` | | `011/0-0` |
| $B,3$ | `010/0-1` | | `010/1-1` |
| $R,R$ | `001/122` | `002/122` | `001/122` |
| $R,1$ | `010/021` | `010/021` | `010/121` |
| $R,2$ | `011/020` | `020/021` | `011/020` |
| $R,3$ | `010/021` | `010/021` | `010/121` |
| $1,1$ | `001/001` | | `001/001` |
| $1,2$ | `011/011` | | `011/011` |
| $1,3$ | `001/001` | | `001/001` |
| $2,2$ | `022/010` | | `022/010` |
| $2,3$ | `001/001` | | `001/001` |
| $3,3$ | `010/001` | | `022/010` |

Of the $3\cdot5^2=75$ ordered inputs, $25+9+25=59$ meet the hypothesis. For example `002/1-2` has rows $(2,0,1),(0,0),(0,2,2)$. The two edges coloured $0$ compare one to two and two to one, and the edge coloured $2$ compares two to one. The ordinary exterior edge at $0$ has count one, different from its prescribed two, and the red spoke at $2$ has count two, different from three.

For length at least four we need words of at least three point sites. The following pseudocode specifies the representative families without requiring any stored data. In the code, a matrix is a set of port pairs, multiplication is the nine-row operation above, and equality is entrywise. The five point matrices are obtained directly from Definition 5.3.

```text
representatives(k):
    S = {D}
    repeat k times:
        S = {A_s M for each point type s and each M in S}
    queue = a list of S
    while queue is nonempty:
        remove a matrix M from queue
        for each point type s:
            N = A_s M
            if N is absent from S:
                insert N in S and append N to queue
    return all M in S with no proper subset in S
```

The loop terminates since there are at most $2^{81}$ matrices. It enumerates exactly the matrices of point words of length at least $k$, by the recurrence for $W$. The sizes before and after taking inclusion-minimal elements are as follows.

| Initial length $k$ | Distinct endpoint matrices | Minimal matrices |
|---:|---:|---:|
| 1 | 1,232 | 123 |
| 3 | 1,209 | 114 |

For each of the 114 matrices $M$ in the second row and each $d=1,2,3$, take $a,b$ in $\lbrace 0,1,2\rbrace$ and an ordinary colour $c$ for the third edge. In $(a,b,c)$ require the count of $c$ to differ from $d$. Let $p,q$ be the ports for $a,b$ in this row. Test $(q,p)\in M$. At least one of the 18 trials succeeds for each of the 342 pairs $(M,d)$. These loops and the definition of a point site specify the entire long-cycle check.

The certificate proof verifies inclusions, which suffice since a successful pair remains successful in a larger relation. It checks the five one-site products, the 25 two-site products and a representative contained in each of the 125 three-site seeds. For each of the $5\cdot114=570$ possible prepends it checks a representative contained in $A_sM$. Induction gives a certified subset of $W(w)$ at **every** length at least three. The 342 closure witnesses and the short triangle checks complete `Ports.cycle_tables`. ∎

**Lemma 6.3 (three arms).** Join a cubic star to another cubic star or to the three exterior slots of a triangle by three arms. Each arm is a word of the nine tile types, with a direct edge allowed for at most one arm. There are simultaneous counted ports at the two ends, compatible along all three arms.

*Proof.* Besides the five point types there are four triangle types, in the order with third slot $B,U_1,U_2,U_3$. As a check on constructing the nine $A_s$, their respective numbers of set bits in this order (points first) are

$$
18,\ 16,\ 20,\ 18,\ 28,\quad 54,\ 66,\ 50,\ 76.
$$

For the five points one tests the $5\cdot9^2$ input-output port pairs using one linked incoming edge and a counted row. For the four triangles one tests $4\cdot9^2$ pairs, enumerating internal colours and the possible third colour by Definition 5.3. In Lean each stored incoming bit must have a valid local witness.

Let $F$ be the 123 minimal matrices from the $k=1$ row above. Test, for all nine types $s$, that $A_sD$ contains some member of $F$. Also test that for every $M\in F$, $A_sM$ contains a member of $F$. These are nine seeds and $9\cdot123=1{,}107$ inclusions to witness. They cover words containing triangle tiles too. By induction every nonempty word contains one of the 123 representative relations in its endpoint relation. Give the empty word its own index, with matrix $D$.

It remains to check two finite assertions about triples of these 124 indexed matrices. The following pseudocode is a direct check. End rows are ordered. A star row is obtained from each of the $3^3$ colour triples by taking the three actual multiplicities. Triangle rows are obtained from the $3^6$ choices of exterior and internal colours, retaining rows satisfying the three internal inequalities and discarding duplicate exterior port triples.

```text
M[0] = D
M[1..123] = representatives(1), in any fixed order
for End in {star rows, triangle rows}:
    H = all pairs (a,b) of a star row a and a row b in End
    for position t in {0,1,2} and index i in {0,...,123}:
        S[t,i] = {(a,b) in H such that (a[t],b[t]) belongs to M[i]}
    for each ordered triple (i,j,k) with at most one zero:
        check that S[0,i] intersect S[1,j] intersect S[2,k] is nonempty
```

There are 27 star rows and 132 different exterior triangle rows, hence 729 or 3,564 candidate pairs in $H$. The number of legal ordered triples for **each** end type is $123^3+3\cdot123^2=1{,}906{,}254$. All intersections in the last line are nonempty. A member of the intersection supplies both endpoint rows at once. Each of the three witnesses can then be realized within its arm.

Here are the sizes of the smaller certificate used by `Ports.theta_tables`. A support is the subset of the chosen hub pairs satisfying one arm at its specified position. Each nonempty-arm support contains one of the indicated smaller supports. The direct-edge choice is kept separately at each position.

| Far end | Chosen hub pairs | Smaller supports by position (nonempty arms) | Two-position masks, no direct arm | Two-position masks, one direct arm |
|---|---:|---|---:|---:|
| Star | 38 | 31, 50, 43 | 27 | 12 |
| Triangle | 22 | 19, 24, 20 | 26 | 9 |

The checker first verifies $2\cdot3\cdot124=744$ individual support inclusions, one for each end type, position and arm index. For each pair of choices at positions 0 and 1 with at most one direct arm, it then verifies that their intersection contains a stored two-position mask in the appropriate column. Every such mask meets every permitted smaller support at position 2, including its direct choice exactly when that choice is still available. Each hub is checked at both ends, including the three internal colours of a triangular end. For each set support bit, its two ports at that position must belong to the indexed arm matrix. This last implication ranges over two end types, three positions, 124 arm indices and 38 bit positions. The triangular lookup uses its 22 hub rows cyclically. A common bit therefore supplies a valid witness for every arm. For a star end the first-two-position check treats $31\cdot50=1{,}550$ pairs with no direct arm and $31+50=81$ with one. For a triangle end the counts are $19\cdot24=456$ and $19+24=43$. The last-position tests number $27\cdot44+12\cdot43=1{,}704$ and $26\cdot21+9\cdot20=726$, respectively. These subset and intersection tests verify the same triple condition. Neither this check nor the word induction imposes an upper bound on the lengths of the three arms. ∎

**Lemma 6.4 (pendant cycle).** A cycle of length at least three with one pendant edge has a separating colouring in the two ordinary colours.

*Proof.* At the attachment vertex use $U_1$, since the pendant end has degree one. Restrict the colours of both ring edges there and at every other site to $0,1$. On the six corresponding ports let $D_2$ be the link relation and $T$ the bare point relation on ordinary colours. With $n$ bare sites in the remainder of the ring, put $P_0=D_2$ and $P_{n+1}=D_2TP_n$. Here is the entire periodic calculation. Each of the six row entries is a hexadecimal bit mask, with low bit at column zero. The last column gives the left, right and pendant colours at the attachment.

| $n$ | Row 0 | Row 1 | Row 2 | Row 3 | Row 4 | Row 5 | Colours |
|---:|---|---|---|---|---|---|---|
| 0 | 06 | 05 | 03 | 30 | 28 | 18 | |
| 1 | 05 | 30 | 35 | 28 | 06 | 2e | 000 |
| 2 | 30 | 28 | 38 | 06 | 05 | 07 | 010 |
| 3 | 28 | 06 | 2e | 05 | 30 | 35 | 000 |
| 4 | 06 | 05 | 07 | 30 | 28 | 38 | 000 |

For example the only pairs of indices in $T$ are $(1,1),(0,3),(3,0),(4,4)$. Multiplying once more gives $P_5=P_1$, so all positive powers recur with period four. In each witness the pendant colour occurs at least twice at the attachment. The path from the right port back to the left uses entry $(2,2)$ for `000` and entry $(3,1)$ for `010`. These bits are present in their rows. A cycle of length $n+1$ has $n\ge2$ bare sites, covered by these four closures. The finite products and the four witnesses are verified in `Ports.pendant_cycle_tables`. ∎

## 7. Root choice and reconstruction

**Lemma 7.1 (choice of root).** At least one of the following constructions applies to $J$.

1. $J$ is a single cycle.
2. A cycle bag incident to a bridge has length at least four or has a spoke to $I$. Call it an *eligible root*.
3. Every bag is a point or a triangle with no spoke to $I$.

*Proof.* In the absence of an eligible root, a cycle bag of length at least four, or a cycle bag with a spoke, has no incident bridge. Connectedness of the tree of bags makes it the sole bag, giving the first case. If there is no such cycle, Lemma 4.5 gives the third case, including the possibility that $J$ is a tree. ∎

**Lemma 7.2 (single cycle).** If $J$ is a cycle, then $G$ has a separating three-colouring.

*Proof.* Pick $w\in I$ and one of its neighbours $v$ on the cycle. Take the edges of the cycle and the single spoke $vw$ as the graph of Lemma 6.4. Give these edges its binary colouring. Colour all other spokes red. The binary colour degrees in the full graph are exactly those in the pendant-cycle colouring. Each cycle vertex already has two distinct cycle neighbours, so it has at most one spoke. A red edge consequently sees red degree one on the cycle. At $w$ it sees red degree two, and at any other centre it sees three. These edges exhaust $G$ by independence. The same argument works when the cycle is a triangle. ∎

**Lemma 7.3 (eligible root).** If $J$ has an eligible root, then $G$ has a separating three-colouring.

*Proof.* Give every centre a monochromatic red row and root the tree of bags at the eligible cycle. For a nonroot point, reserve its parent edge. Its other two slots, padding by missing slots as necessary, correspond to spokes or to children that have offered multiplicities. Lemma 6.1 gives a point response in both parent colours. Equivalently one can enumerate the actual $m$ neighbours, choose the parent, and assign one of four demands (red or a binary multiplicity) to each neighbour. The point calculation in Lean checks $\sum_{m=1}^3 m4^m=228$ such indexed inputs. The parent demand is immaterial here.

On a cycle, number the vertices starting at the incidence of a distinguished bridge. The two neighbours in the cycle use two different places in the row at each vertex. The optional third is missing, a spoke, or a bridge to a unique adjacent bag. This gives exactly the site types of Definition 5.3. For a nonroot cycle, distinguish its parent bridge and use a provisional remote multiplicity of **one** there. Lemma 6.2 closes even a triangle under that assumption. Its chosen parent hue is ordinary. Keep its *local* multiplicity as the offer to the parent. Interchanging $0$ and $1$ in the whole bag gives the other parent hue at this same multiplicity, preserving every internal inequality, every red spoke and every child's demand. The provisional remote multiplicity has served only to produce an offer.

At the root distinguish any incident bridge and take its child's actual demand. If the root has length at least four there is no restriction on that demand. If it is a triangle, its spoke is at another site, since a vertex on a cycle has at most one third edge. Thus the red-site alternative of Lemma 6.2 applies. The root can meet all demands at once.

Lemma 5.4 now makes all actual bridge ends link. Red spokes also link, including at a point incident to two different centres. Its single counted row tests each such incidence against the remote red degree three. There is no edge between centres. Lemma 5.2 gives a colouring of $G$. ∎

**Lemma 7.4 (placing two marks).** Suppose every bag is a point or a triangle without a spoke. For any chosen $w\in I$ we can enter the tree of bags through one spoke of $w$. Exactly two further contacts lead back to $w$. The resulting three arms from $w$ to one junction use the nine tile types of Definition 5.3 after the off-arm branches are closed. At most one arm is direct.

*Proof.* The three distinct neighbours $v_0,v_1,v_2$ of $w$ lie in three different singleton bags. Indeed they are in $J$, a triangle bag cannot meet a spoke, and a singleton contains just one vertex. Root the tree at $v_0$, using $wv_0$ as the entering edge. Reserve $w$ for a new, possibly nonmonochromatic, row. Treat a contact with $I\setminus\lbrace w\rbrace$ as a fixed red end and mark a remaining contact with $w$.

Here is the explicit accounting of the incidences. In a point entered at $v$ from $p$, list $p$ followed by the other neighbours of $v$, at most two. In a triangle entered at $v$ from $p$, write its other vertices as $a,b$. The three rows of neighbour names are

$$
(v:\ p,a,b),\qquad (a:\ v,b,\text{optional }x),\qquad
(b:\ v,a,\text{optional }y).
$$

Each optional entry is the sole possible neighbour beyond the two listed at that vertex. Each name occurs once *within its row*. If two different vertices have contacts with the same exterior vertex, the ordered incidences retain their different origins. At a nonroot bag the entering edge is uniquely determined by the parent bridge. Every listed outgoing incidence to another bag is its child bridge, by Lemma 4.5 and the orientation of a tree, and each child occurs once. An outgoing incidence to $I$ is a terminal contact. Expanding the child lists terminates since the distance from the root strictly increases in a finite tree. Each bag is visited once, and each vertex of $J$ has one complete row of original neighbours.

Counting occurrences of $w$ in these rows gives three. The root uses one on entry, leaving two marks, at $v_1,v_2$. No immediate child slot of the root is another edge from $v_0$ to $w$. A point cannot have two slots leading directly to $w$ because its neighbour list has no repetitions. A triangle has no such slot at all.

Starting at the root, follow the common route to the marks up to the first place where they enter different slots. A slot may itself be a marked contact. This first split exists because there are two distinct marked contacts in a finite tree. Equivalently, its bag is the unique common vertex of the three pairwise paths between the bags of $v_0,v_1,v_2$. It is the junction. Each component branching off the three routes has no marks. Starting at its farthest leaves, apply Lemma 6.1. A missing terminal is $B$, a fixed spoke is $R$, and a child subtree offers $U_d$ for some $d$. A point on a route has two through incidences and at most one such side slot. A triangular tile has its two through incidences at different vertices, since each vertex has at most one exterior edge. Its third slot is missing or binary by the no-spoke hypothesis. Thus along each arm we obtain precisely the permitted tiles. In particular a branch containing just one mark can be read tile by tile to that mark, keeping a witness for its unmarked side branch at every step. An arm with zero tiles is an edge from $w$ straight to the junction. This can occur only if the junction is the singleton bag of one of the three distinct $v_i$. ∎

**Lemma 7.5 (restoring the centre).** In the third case of Lemma 7.1 the graph $G$ has a separating three-colouring.

*Proof.* Apply Lemma 6.3 to the arms in Lemma 7.4, with the first star at $w$. At the junction, a point has three counted incidences. A triangle has one exterior incidence at each of its three vertices and three witnessed internal edge colours. Orient all arms from $w$ to the junction, reversing their words when necessary. Symmetry of the tile relations makes reversal valid. The common endpoint choice from Lemma 6.3 now realizes all three arms. Unpack each relation product to obtain the intermediate ports, the local site choices and the colours internal to triangle tiles. At each binary side slot the local hue selects its stored child witness of the specified multiplicity. Continue outwards until every off-arm subtree has been read. Each fixed red slot has tested its local red multiplicity against three.

For clarity, reconstruct an incidence as a triple $(u,v,p)$ with its actual neighbour name $v$. When two correct ports have been matched on $uv$, record $(u,v,p)$ and $(v,u,q)$. Unions of sets of such pairs preserve the property that every incidence has a linked reverse. At a point the row uses its entering incidence and its present child slots. At a triangle add its three internal pairs as well, using the counted rows from Definition 5.3. These operations assign exactly the rows listed in Lemma 7.4. At $w$ the root contact and the two marks are the three distinct entries of its counted star. At each remaining centre all three entries are red with multiplicity three. Multiple contacts with this same centre therefore give the same prescription there, and their opposite counts have each been checked in their own rows. Every original edge is now accounted for. Lemma 5.2 yields the required colouring. ∎

*Proof of Theorem 1.2.* Apply Lemma 3.1. For a connected graph with a separating four-colouring, the cubic-shore case follows from Lemma 3.3. Apply Lemma 4.3 in the remaining case. Lemma 4.4 handles an empty choice of centres. For a nonempty choice, Lemma 7.1 gives one of Lemmas 7.2, 7.3 and 7.5. Each gives three colours on the original graph. ∎

## 8. Formal verification

The public statement uses a finite vertex type `V`, Mathlib's `SimpleGraph V`, and a function on the actual unordered edges. A colour class is a spanning simple graph whose adjacency is exactly adjacency in the original graph with the specified colour. Thus its degree at a vertex equals the count $d_i(v)$ of Definition 1.1. The formal conclusion uses `Fin 3`, so colour classes may be empty.

The combinatorial proof uses `Fin n` and assigns colours to all unordered pairs. Only pairs that are edges contribute to `colorDeg`. For a nonempty palette we can extend an edge-colouring arbitrarily to nonedges. With a zero-colour palette, a colouring of the edge set forces that set to be empty. A constant colouring into a one-element palette then witnesses the numbered-vertex hypothesis. Conversely, restricting any separating assignment on pairs to the edges gives locally irregular colour classes.

Given $|V|=n$, pull the graph and its edge-colouring back along the bijection between $V$ and `Fin n`. This identifies neighbour sets and induces a graph isomorphism on each colour class, preserving degree. Apply `targetProp` on the numbered graph, restrict its answer to the edge set, and use the inverse isomorphism to carry the colouring back. The argument includes $n=0$. The formal theorem reads

```lean
theorem exists_three_coloring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : G.maxDegree ≤ 3) (hG : IsDecomposable G) :
    ∃ c : G.edgeSet → Fin 3, IsLocallyIrregularEdgeColoring G c
```

The library comprises 53 Lean modules including the root import, about 6,900 lines with documentation and certificate data. The dependency closure for the numbered-vertex theorem comprises 49 of these, including the specification and the certificate modules. The arm certificate consists of 46 arrays with 8,415 entries. The proof checks the represented relations and witnesses in Lean. Python is used to produce the data and to test the construction independently on graphs. The formal proof does not assume the correctness of the generators or of those tests.

With the Lean and Mathlib versions pinned in the repository (v4.36.0), run the following commands from its root.

```sh
lake exe cache get
lake build --wfail
lake env lean -DwarningAsError=true tests/Statements.lean
```

The statement check expresses both formulations in terms of neighbour counts and derives them from the corresponding library theorems. It verifies that their proofs and the public theorem depend on exactly propositional extensionality (`propext`), classical choice (`Classical.choice`) and soundness of quotients (`Quot.sound`). A separate replay imports the built environment, checks the numbered theorem's statement, rechecks all declarations of the library with the Lean kernel over the imported dependencies, and reports the public theorem's axioms. It requires more than 5 GB of memory.

```sh
lake env lean --run Check.lean
```

### Correspondence with the library

Paths below are relative to `SubcubicLocallyIrregular/`. All declaration names are relative to the namespace `SubcubicLocallyIrregular`. Where a lemma combines several results, the files and names are listed in the same order.

| Paper | Lean declaration | File |
|---|---|---|
| Definition 1.1, colour classes | `IsLocallyIrregularEdgeColoring`, `IsDecomposable` | [Statement.lean](../SubcubicLocallyIrregular/Statement.lean) |
| Theorem 1.2 | `targetProp`, `exists_three_coloring` | [FinTheorem.lean](../SubcubicLocallyIrregular/FinTheorem.lean), [Main.lean](../SubcubicLocallyIrregular/Main.lean) |
| Lemma 3.1, reductions | `target_of_four_to_three`, `target_of_connected_reduction` | [PaletteInduction.lean](../SubcubicLocallyIrregular/Reduction/PaletteInduction.lean), [ConnectedReduction.lean](../SubcubicLocallyIrregular/Reduction/ConnectedReduction.lean) |
| Lemma 3.2, comparison labels | `exists_degree_two_labels`, `exists_degree_two_edge_palette` | [DegreeTwoLabels.lean](../SubcubicLocallyIrregular/Palette/DegreeTwoLabels.lean), [DegreeTwoEdgePalette.lean](../SubcubicLocallyIrregular/Palette/DegreeTwoEdgePalette.lean) |
| Lemma 3.3, cubic shore | `exists_thin_shore`, `separableWith_three_of_cubic_shore` | [ThinShore.lean](../SubcubicLocallyIrregular/Palette/ThinShore.lean), [CubicShore.lean](../SubcubicLocallyIrregular/Palette/CubicShore.lean) |
| Definition 4.1, centres and core | `CactusComplement`, `bridgeCore` | [CactusComplement.lean](../SubcubicLocallyIrregular/Decomposition/CactusComplement.lean), [BridgeTree.lean](../SubcubicLocallyIrregular/Decomposition/BridgeTree.lean) |
| Lemma 4.2, deletion | `connected_delete_of_cubic_nonbridges` | [NoncutCubic.lean](../SubcubicLocallyIrregular/Decomposition/NoncutCubic.lean) |
| Lemma 4.3, maximality | `exists_cactus_complement` | [CactusComplement.lean](../SubcubicLocallyIrregular/Decomposition/CactusComplement.lean) |
| Lemma 4.4, empty centre set | `exists_bridge_shifts`, `separableWith_three_of_simple_bridge_core` | [BridgeShifts.lean](../SubcubicLocallyIrregular/Palette/BridgeShifts.lean), [SimpleBridgeCore.lean](../SubcubicLocallyIrregular/Palette/SimpleBridgeCore.lean) |
| Lemma 4.5, structure of bags | `not_isBridge_in_core`, `bridge_tree_facts`, `core_bag_is_cycle` | [NonbridgeCore.lean](../SubcubicLocallyIrregular/Decomposition/NonbridgeCore.lean), [BridgeTree.lean](../SubcubicLocallyIrregular/Decomposition/BridgeTree.lean), [NumberCycleBag.lean](../SubcubicLocallyIrregular/Decomposition/NumberCycleBag.lean) |
| Definitions 5.1 and 5.3, ports and sites | `Ports.Port`, `Ports.link`, `Ports.site`, `Ports.tile`, `Ports.chain` | [PortModel.lean](../SubcubicLocallyIrregular/Ports/PortModel.lean) |
| Lemma 5.2, assembly | `Ports.separableWith_of_star_rows`, `separableWith_of_bag_states` | [RealizeRows.lean](../SubcubicLocallyIrregular/Reconstruction/RealizeRows.lean), [BagStates.lean](../SubcubicLocallyIrregular/Reconstruction/BagStates.lean) |
| Lemma 5.4, tree propagation | `tree_choices`, `binary_tree_responses` | [TreeChoices.lean](../SubcubicLocallyIrregular/Ports/TreeChoices.lean), [BinaryTreeResponses.lean](../SubcubicLocallyIrregular/Ports/BinaryTreeResponses.lean) |
| Lemma 6.1, two closed slots | `Ports.caps_at_node`, `Ports.closed_branch_cap` | [BranchModel.lean](../SubcubicLocallyIrregular/Ports/BranchModel.lean), [ClosedBranch.lean](../SubcubicLocallyIrregular/Ports/ClosedBranch.lean) |
| Lemma 6.2, ordinary cycle | `Ports.cycle_tables` | [CycleTables.lean](../SubcubicLocallyIrregular/Ports/CycleTables.lean) |
| Lemma 6.3, three arms | `Ports.theta_tables` | [ThetaTables.lean](../SubcubicLocallyIrregular/Ports/ThetaTables.lean) |
| Lemma 6.4, pendant cycle | `Ports.pendant_cycle_tables` | [PendantCycle.lean](../SubcubicLocallyIrregular/Ports/PendantCycle.lean) |
| Lemma 7.1, root cases | `cactus_cases` | [CactusCases.lean](../SubcubicLocallyIrregular/Decomposition/CactusCases.lean) |
| Lemma 7.2, pure cycle | `separableWith_of_cycle_complement` | [PureCycleCentres.lean](../SubcubicLocallyIrregular/Reconstruction/PureCycleCentres.lean) |
| Lemma 7.3, eligible cycle | `cycle_bag_state`, `separableWith_of_good_cycle` | [CycleBagResponse.lean](../SubcubicLocallyIrregular/Reconstruction/CycleBagResponse.lean), [RootedCactus.lean](../SubcubicLocallyIrregular/Reconstruction/RootedCactus.lean) |
| Lemma 7.4, marked layout | `marks_of_complete_rosters`, `exists_centre_layout`, `Ports.one_mark_arm` | [RosterMarks.lean](../SubcubicLocallyIrregular/Ports/RosterMarks.lean), [LocatedBranches.lean](../SubcubicLocallyIrregular/Reconstruction/LocatedBranches.lean), [MarkedArm.lean](../SubcubicLocallyIrregular/Ports/MarkedArm.lean) |
| Lemma 7.5, restoration | `Ports.two_mark_star`, `separableWith_of_centre_layout` | [MarkedJunction.lean](../SubcubicLocallyIrregular/Ports/MarkedJunction.lean), [ReadBranchRows.lean](../SubcubicLocallyIrregular/Reconstruction/ReadBranchRows.lean) |

## 9. How this proof was found

The proof and its Lean formalization were found by an AI system, OpenAI's GPT-6.2 Astra running in Codex, given only the statement in Lean and a short list of known techniques, without internet access. At the maintainer's request, the runs were set up and supervised with Anthropic's Claude. Codex also wrote this text. No mathematician has refereed it. The Lean kernel guarantees the theorem as stated in `Statement.lean`. That guarantee does not extend to the prose.

## References

- **[BBPW15]** O. Baudon, J. Bensmail, J. Przybyło, M. Woźniak, *On decomposing regular graphs into locally irregular subgraphs*, European Journal of Combinatorics 49 (2015), 90–104. [DOI](https://doi.org/10.1016/j.ejc.2015.02.031)
- **[BBHSS18]** O. Baudon, J. Bensmail, H. Hocquard, M. Senhaji, É. Sopena, *On locally irregular decompositions of subcubic graphs*, Opuscula Mathematica 38 (2018), no. 6, 795–817. [DOI](https://doi.org/10.7494/opmath.2018.38.6.795)
- **[BMT17]** J. Bensmail, M. Merker, C. Thomassen, *Decomposing graphs into a constant number of locally irregular subgraphs*, European Journal of Combinatorics 60 (2017), 124–134. [DOI](https://doi.org/10.1016/j.ejc.2016.09.011) · [arXiv:1604.00235](https://arxiv.org/abs/1604.00235)
- **[LPS18]** B. Lužar, J. Przybyło, R. Soták, *New bounds for locally irregular chromatic index of bipartite and subcubic graphs*, Journal of Combinatorial Optimization 36 (2018), 1425–1438. [DOI](https://doi.org/10.1007/s10878-018-0313-7) · [arXiv:1611.02341](https://arxiv.org/abs/1611.02341)
- **[SS21]** J. Sedlar, R. Škrekovski, *Remarks on the Local Irregularity Conjecture*, Mathematics 9 (2021), no. 24, article 3209. [DOI](https://doi.org/10.3390/math9243209) · [arXiv:2111.08111](https://arxiv.org/abs/2111.08111)
- **[SS22]** J. Sedlar, R. Škrekovski, *Local Irregularity Conjecture vs. cacti*, Discrete Applied Mathematics 343 (2024), 115–133. [DOI](https://doi.org/10.1016/j.dam.2023.10.005) · [arXiv:2207.03941](https://arxiv.org/abs/2207.03941)
- **[LMRSSS23]** B. Lužar, M. Maceková, S. Rindošová, R. Soták, K. Sroková, K. Štorgel, *Locally irregular edge-coloring of subcubic graphs*, Discrete Applied Mathematics 339 (2023), 136–148. [DOI](https://doi.org/10.1016/j.dam.2023.06.020) · [arXiv:2210.04649](https://arxiv.org/abs/2210.04649)
- **[LMSS26]** C. N. Lintzmayer, G. O. Mota, M. Sambinelli, V. F. dos Santos, *An 18-colour bound for locally irregular decompositions*, arXiv:2609.09355 (2026). [arXiv:2609.09355](https://arxiv.org/abs/2609.09355)
- **[SC888]** *Revised Local Irregularity Conjecture, subcubic case*, issue 888 of the GitHub repository `1337isnot1337/solved-conjectures`, opened by aadrianvv on 26 November 2026, last comment 27 November 2026. [Public issue](https://github.com/1337isnot1337/solved-conjectures/issues/888)
