# Proof guide

[Statements](Challenge.lean) · [Solutions](Solution.lean) · [Axiom audit](AxiomAudit.lean)

The shortest route through the main proof starts at
[`Local.order_on_quotient_over`](NIPOrders/Local/Orders.lean).
It constructs an unstable binary relation on the given set, applies the
order theorem in the language of that relation, and translates the
result back with its parameters. The real-tuple and theory-level
theorems then follow in the same file.

## Reading the statements

**Finite patterns.** [`HasOrderProperty`](Challenge.lean#L36) asks for
half-graphs of every finite size, with incidence exactly when $i<j$.
`Shatters R n` asks for $n$ columns on which all subsets occur as row
traces. For a theory, instability is witnessed by a single formula in one
model. NIP quantifies over models and formulas, with a finite obstruction
to shattering for each. The model universe is a parameter of these
definitions. The original complete-theory target takes it to be the
maximum of the two language universes.

**Saturation.** [`CountablySaturated`](Challenge.lean#L84) realizes
countably many finitely satisfiable definable conditions in countably
many variables. Parameters from the ambient model are allowed. The
[ultrapower proof](NIPOrders/Local/Saturation.lean) verifies this property
for the ultrapower over a nonprincipal ultrafilter on the natural numbers.
This construction supplies saturation for the theory-level result.
The local results take saturation of the given model as a hypothesis.

**Parameters and imaginaries.** In Mathlib's single-sorted language, the
representatives form a definable set $D$ of finite tuples. A surjection
$q : D → X$ with definable kernel presents the quotient. No section of
$q$ has to be definable. [`UnstableQuotient`](Challenge.lean#L110) asks
that the images of the fibers of a formula have the order property.
Fixed parameters in the witness can travel in the column tuple.

For an original imaginary base, take $B$ to contain all codes of the
relevant finite tuple of imaginary parameters.
[`DefinableOver`](Challenge.lean#L129) requires one formula over the
real base $A$ to work for every code in $B$. The hypothesis includes
nonemptiness of $B$. [`FamilyOver`](Challenge.lean#L145) also keeps
representatives of the **new** parameters and both arguments free.
The resulting family is invariant under all these choices. Just one
member of the family, at a particular finite tuple of points of $X$,
has to be a total preorder. This is a presentation of imaginaries by
real tuples and equivalence relations. The project does not construct
a general multisorted language for the entire imaginary expansion.

## From an unstable set to a binary relation

1. [`Local.projected_fibers`](NIPOrders/Local/Reduction.lean) expresses
   membership in a projected fiber by quantifying over another
   representative in the same class. This retains uniformity over $B$.
2. [`Local.adjacent`](NIPOrders/Local/Patterns.lean) and
   [`Local.finite_tests`](NIPOrders/Local/Swap.lean) implement the
   adjacent interchange from the introduction. Thin the rows until
   increasing sublists of a fixed size have the same possible traces.
   Every initial segment occurs. NIP applied to the transpose forces a
   missing trace. Minimize the sum of its indices. Moving a positive
   answer one step to the left makes the trace possible. The test for
   the two adjacent entries detects their order.
3. [`Local.binary`](NIPOrders/Local/Reduction.lean) uses saturation to
   fix one finite tuple of rows for all lengths. The resulting relation
   on $X$ is an instance of a uniformly definable family over the
   original base.

## The proof in the binary language

The modules below are in `NIPOrders.Cuts`. The proof works by
contradiction. Assume `ShortOrders X`, meaning every definable total
preorder on a definable subset of $X$ has bounded strict chains.

### Systems, types and incomparability in Sections 2 and 3

[Language](NIPOrders/Cuts/Language.lean) defines tests using equality,
one binary predicate, Boolean operations and quantification.
Each test uses finitely many coordinates. Over a countable base there
are only countably many distinct tests on any of the tuple spaces used
here. [Types](NIPOrders/Cuts/Types.lean) supplies type-definable sets,
equality of types, extension and finite satisfiability. The proofs use
realized types and ultrafilters.

A [system](NIPOrders/Cuts/Systems.lean) specifies rows, column domains
and inequalities modulo definable equivalence relations. In a direction,
the same rows give simultaneous half-graphs with prescribed orientations
on all the column lists. `Stage.exists_reflecting` refines a long system
by resolving countably many requirements, retaining arbitrarily large
finite diagrams.

* [Directions](NIPOrders/Cuts/Directions.lean) proves the criterion
  `Stage.Reflecting.large_iff` for restrictions of a single domain and
  constructs coheirs with prescribed answers. Interleaving recovers
  finite diagrams from these answers.
* [Differences](NIPOrders/Cuts/Differences.lean#L727) gives one choice
  of definable neighborhoods on which actual trace differences yield
  directions. [`project_iff`](NIPOrders/Cuts/Differences.lean#L863)
  characterizes projected words by realization at every choice of the
  corresponding columns.
* [Samples](NIPOrders/Cuts/Samples.lean) bounds the number of local
  traces using truncated cardinalities of differences.
  [Incomparable](NIPOrders/Cuts/Incomparable.lean#L781) uses a minimal
  family of positive sets and the five-set covering argument to obtain
  an incomparable row whose type over the given row is finitely
  satisfiable in the base. This proves the consequence of Proposition
  2.2 needed for a reflecting system.
* [Rectangles](NIPOrders/Cuts/Rectangles.lean#L107) applies
  incomparability to strict inclusion of traces. Both signs are then
  possible at one entry while retaining the sign at another.
  Reversal gives all four directions. Iterating on copies of a
  rectangle with the order property gives arbitrarily large induced
  matchings, the form of Corollary 3.4 used below.

### The threshold, independent cuts and products in Section 4

[PersistentWords](NIPOrders/Cuts/PersistentWords.lean) allows a refinement
to add auxiliary lists. A projected language is persistent if no such
refinement shrinks it. A first obstruction to extending alternating
words defines a threshold $d$. The proof that this threshold exists
uses the NIP bound. [IndependentCuts](NIPOrders/Cuts/IndependentCuts.lean)
raises simultaneous run counts and obtains the strong shattering needed
for the direction count. See also [Alternation](NIPOrders/Alternation.lean)
and [ProjectionLimits](NIPOrders/ProjectionLimits.lean).

[Tables](NIPOrders/Cuts/Tables.lean) constructs finite tables of cuts.
[Indiscernibles](NIPOrders/Cuts/Indiscernibles.lean) extracts mutually
indiscernible rational sequences and allows independent replacement of
entries by realizations of limit types. The argument for products is a
point where the proof differs from the manuscript. In
[Insertion](NIPOrders/Cuts/Insertion.lean) and
[Products](NIPOrders/Cuts/Products.lean#L419), maximal alternating blocks
and the NIP bound give a rectangle deciding one formula while retaining
the prescribed tables. Reflection gives
[`Stage.Reflecting.product_complete`](NIPOrders/Cuts/Products.lean#L567).
This is the product argument for the systems used here. The general
domination theorem cited in the manuscript is outside the scope of this
development.

[`Threshold.lists`](NIPOrders/Cuts/Control.lean#L275) removes fixed
exterior answers. [`DirectionTheorem`](NIPOrders/Cuts/DirectionTheorem.lean)
collects the conclusions for a fixed unstable definable binary relation.

* The threshold is strictly below the VC dimension. Arbitrarily long
  persistent lists have exactly the words with at most $d$ changes.
* A list of length $n+1$ has at least
  $2\sum_{j=0}^{d}\binom{n}{j}$ directions. Containment in the bounded
  change language implies equality.
* On at most $d+1$ distinct entries of a reflecting system the column
  types are weakly orthogonal. [Lists](NIPOrders/Cuts/Lists.lean) shows
  that $d+2$ is the first possible failure both of fullness and of weak
  orthogonality. [CutArrays](NIPOrders/Cuts/CutArrays.lean) realizes all
  tuples of lower sets on $d+1$ rational sequences, with orientations
  chosen before the cuts.

### Definable rows and trace inclusion in Sections 5 and 6

[`Tight.control`](NIPOrders/Cuts/Control.lean#L608) gives a definable
row neighborhood and an equivalence relation. Inequivalent rows can
only have allowed words with at most $d$ changes. Equivalent rows agree
on the retained column types. [Upper](NIPOrders/Cuts/Upper.lean#L400)
obtains common upper bounds for prescribed trace comparisons on
sufficiently spaced positions.

Under `ShortOrders`, the two-entry result rules out $d=0$. For positive
$d$, fix the alternating section $W$ and two endpoint columns $z,v$.
An edge is a witness $x$ in $W$ such that $R(x,v)$ holds and $R(x,z)$
fails. Thus an edge is exactly a failure of inclusion of the trace at
$v$ in the trace at $z$.

[Edges](NIPOrders/Cuts/Edges.lean#L412) gives the order property for
this edge relation. [Movement](NIPOrders/Cuts/Movement.lean) varies
the section by conjugacy and moves witnesses to give each edge one of
$d$ colors. Witnesses of the same color on opposite sides of a nonedge
are strictly ordered by their traces at the middle position.
Consequently two edges of an induced matching cannot share a color.
[`Frame.impossible`](NIPOrders/Cuts/Movement.lean#L361) contradicts
the matchings from Corollary 3.4. This finishes `reduct_theorem`.

For the separate statement about inclusion, positivity of $d$ suffices.
[ColorFormula](NIPOrders/Cuts/ColorFormula.lean) and
[Inclusion](NIPOrders/Cuts/Inclusion.lean#L113) pass to definable endpoint
neighborhoods. Each color gives a factor with nested fibers. Their
intersection is the desired inclusion relation. A finite intersection
of instances needs at most one instance per factor, as proved in
[Breadth](NIPOrders/Breadth.lean). The factors themselves need not be
definable.

## Returning to the ambient language

[HomeOrder](NIPOrders/Local/HomeOrder.lean) puts all points outside a
definable ordered subset into a single bottom class. Saturation turns
arbitrarily long finite strict chains into one infinite chain. Thus a
failure of the desired conclusion on the whole set would imply exactly
the short-order hypothesis used in the contradiction.

[Presentation](NIPOrders/Local/Presentation.lean) translates each test by
induction. Equality becomes the kernel relation and quantification ranges
over representatives in $D$. [Restricted](NIPOrders/Local/Restricted.lean)
transfers saturation and NIP. [Transfer](NIPOrders/Local/Transfer.lean)
extracts the finite support of the defining test, combines it with the
points used by the original binary relation and translates the resulting
family with all parameters free. No representatives used just to check
NIP or saturation become extra defining parameters.

[Orders](NIPOrders/Local/Orders.lean) specializes to the identity
presentation and applies the local theorem to all object tuples in the
ultrapower. The helper `interpretation_of_instability` works without
completeness. The first public theorem retains the original completeness
hypothesis. [Corollaries](NIPOrders/Corollaries.lean) constructs the actual
ordered quotient. [Incomparability](NIPOrders/Incomparability.lean) turns
the parameters into coordinates and tests the preorder axioms in each
fiber. Strict comparison is confined to a single good fiber. The proof
rules out a half-graph of length three for incomparability.

Finally, [Local/Traces](NIPOrders/Local/Traces.lean) transfers the sets
and inclusion formula from the binary reduct to the original language.
[Local/FourDirections](NIPOrders/Local/FourDirections.lean) verifies
that every system used for the first failure of fullness fits the public
hypothesis [`AllPairsFull`](Challenge.lean#L174). Countability follows
from the syntax of tests. Passing to even positions makes rows distinct,
since an intermediate column distinguishes any two of them. This
argument retains all auxiliary entries. Fullness on pairs therefore
forces $d>0$ and gives the seventh theorem.

## Scope

The three named theorems of the draft are represented at different
levels. Theorem 1.1 has both assertions among the compared declarations.
The full direction count and weak orthogonality of Theorem 4.1 are
library results for regular finite systems in the binary reduct. The
last compared theorem combines independent cuts with Theorem 6.2 in
the ambient language under the four-direction hypothesis. The local
library also treats inclusion on presented quotients. The development
does not claim a standalone formalization of every general background
lemma or of arbitrary infinite systems of unrelated formulas.
