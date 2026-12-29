# Model and proof differences

A word of length n records n consecutive edges. Its faces drop the first
letter, merge successive pairs by addition, and drop the last letter in
that order. Empty, constant and repeated words are retained. The cycle
condition tests the alternating boundary against all functions on words.
This includes the indicator of each individual face, so it checks every
coefficient. With integer or 2-adic integer coefficients the tests are
integer-valued and evaluated by scalar extension.

* Defs, Arithmetic, Cap, Slice and Triples prove that the two complementary
  cuts produce detected cycles from disjoint sets of terms. The dimension
  three calculation uses explicit homotopies to switch the order of the
  tests and to eliminate the parity cube.
* Tape, Toggle, Alternating, Detection and Exact build the two alternating
  families with prescribed parity and verify all face cancellations.
  In odd degree the test is carry powers followed by parity.
* Faces, One, Two and Classify split on the parity of the first and last
  letters and test matching face pairs. Matches specifies the half-turn
  intrinsically as a nonzero element b with b+b=0. The order of the words
  with odd ends need not be fixed. The disjunction selects which word has
  even ends. The last two disjunctions say s lies in both pairs {a,a+b}
  and {c,c+b}.
* Signs and Impossible work directly modulo four. An indicator on faces
  of type 11 forces equality of the first two signed coefficients after
  checking the mixed and 00 counts. With equal coefficients a correction
  has odd ends and must have an impossible middle letter. An absent
  correction can be represented by the null-boundary word [0,0,0].
* Reduce, Base, WeightedCap and Precision extract the odd terms
  and at most one correction from a hypothetical cheap cycle. They work
  with the complementary cut 1−carry, reversing the sign of one entire
  cut from the paper. The integral cocycle equation controls both cuts.
* Transport, Projective and Padic use the standard bar cycle
  with all fixed letters equal to one, and intermediate letters varying
  independently. For 2-adic coefficients the mod-four cost is proved to
  be at most twice the mass using the genuine 2-adic integer norm.
