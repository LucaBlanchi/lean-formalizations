# Correspondence with the paper

Theorem 1 is `StrongSiblings.quantitative`. For every prime p and every n ≥ 3 the selected family consists of m groups of order p^(4n+4), where

    p^(n−3) ≤ m gcd(n, p(p²−1)),     m ≤ p^(n−3).

When gcd(n, p(p²−1)) = 1, the Witt vector family has exactly p^(n−3) isomorphism types. In [Count.lean](Proofs/Count.lean), Family D is the quotient of the entire parameter field by group isomorphism. The bounds apply to its cardinality. They do not assert maximality among all families of strong siblings. `StrongSiblings.arbitrary_families` gives the unboundedness asked for by Eick and Schanze, including p = 2.

## Definitions

* The witnesses are actual groups indexed by Fin m. Each is finite and nonabelian. Its centre consists exactly of single commutators. This stronger class-two condition identifies both nontrivial intermediate terms of the two central series with the centre.
* The matching of proper subgroups preserves group isomorphism types and the conjugacy relation in both directions. It includes the trivial subgroup with its own flag and also flags the centre and the Mathlib Frattini subgroup.
* The quotient matching is independent. Its domain consists of nontrivial normal subgroups, including the whole group. Its values give isomorphisms of the corresponding Mathlib quotients.
* A single bijection of underlying sets matches conjugacy and all natural power maps up to conjugacy. Natural powers include all integer powers for finite groups of equal order, by reduction modulo this order. The common columns give the same irreducible trace functions in both directions, for every algebraically closed field and hence in particular over the complex numbers. This states equality of the sets of character rows directly, without choosing an ordering of irreducibles.

## Alternative proof

1. Ring, Projection, Data, Vec and Group construct a group on two copies of the Witt ring W₂(K) and a central pair in W₂(Fp), with K of size p^n. The two cocycle coordinates use one additive functional and its translate by a lifted field generator. The lifts vary by p times the parameter. Frat identifies the Frattini subgroup using generation modulo p.
2. Rigidity, Pencil, Twist and PencilAction recover a field automorphism from an isomorphism of groups. Projective and Period bound the possible automorphisms by the common exponent of the Galois group and PGL₂. Quadratic shows that parameters with the same twist differ by a polynomial of degree at most two in the generator. Backshift realizes all these shifts. Count bounds the number of orbits from both sides. This avoids Pfaffians.
3. Deriv and Plane solve the infinitesimal equations by differentiating the power basis on a hyperplane. Split splits the p-torsion of an abelian extension onto the residue subspace. Delta and Move give the local correction even at p = 2.
4. Cut, Fit, Assemble and Proper pair subgroups with fixed projection and central intersection, preserving normalizer size. Partition, Orbit and Match turn these counts into a bijection of whole conjugacy classes. Kernel and Quotients construct the independent quotient matching.
5. Schur and Chars use the nontrivial kernel of every irreducible representation to reuse the quotient correction. The character vanishes off the Frattini subgroup when the correction is needed. Power checks powers separately, including the case of a primitive vector killed by the exponent.

The proof does not identify this family with the companion matrix construction of §2. The Pfaffian classification, the class-algebra argument and the alternative odd-prime deduction in §6 are outside the formalization.
