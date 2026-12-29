module

public import Proofs.Defs

@[expose] public section

namespace ProductVolume.Saving
noncomputable section

abbrev V := Fin 4 × Fin 3
abbrev Test := V → V → V → V → V → ℝ

def exchange (i j : Fin 4) (v : V) : V := (Equiv.swap i j v.1, v.2)

/-- Abstract local hypotheses on oriented five-tuples. No probabilistic
independence and no global alternation of the four rows are needed. -/
structure Rules (F : Test) (T : ℝ) : Prop where
  bound : ∀ a b c d e, |F a b c d e| ≤ T
  ab : ∀ a b c d e, F a b c d e =
    -F (exchange 0 1 a) (exchange 0 1 b) (exchange 0 1 c) (exchange 0 1 d) (exchange 0 1 e)
  bd : ∀ (a b c d e : V), a.1 ≠ 0 ∧ b.1 ≠ 0 ∧ c.1 ≠ 0 ∧ d.1 ≠ 0 ∧ e.1 ≠ 0 →
    F a b c d e =
      -F (exchange 1 3 a) (exchange 1 3 b) (exchange 1 3 c) (exchange 1 3 d) (exchange 1 3 e)
  absent : ∀ (i : Fin 3) (a b c d e : V), a.2 ≠ i ∧ b.2 ≠ i ∧ c.2 ≠ i ∧ d.2 ≠ i ∧ e.2 ≠ i →
    F a b c d e = 0
  s0 : ∀ a b c d e, F a b c d e = -F b a c d e
  s1 : ∀ a b c d e, F a b c d e = -F a c b d e
  s2 : ∀ a b c d e, F a b c d e = -F a b d c e
  s3 : ∀ a b c d e, F a b c d e = -F a b c e d
  closed : ∀ a b c d e f,
    F b c d e f - F a c d e f + F a b d e f - F a b c e f + F a b c d f - F a b c d e = 0

abbrev A0 : V := (0, 0)
abbrev A1 : V := (0, 1)
abbrev A2 : V := (0, 2)
abbrev B0 : V := (1, 0)
abbrev B1 : V := (1, 1)
abbrev B2 : V := (1, 2)
abbrev C0 : V := (2, 0)
abbrev C1 : V := (2, 1)
abbrev C2 : V := (2, 2)
abbrev D0 : V := (3, 0)
abbrev D1 : V := (3, 1)
abbrev D2 : V := (3, 2)

variable {F : Test} {T : ℝ} (h : Rules F T)
include h

private theorem eq0 : F C0 B0 D0 D1 D2 = -F B0 B1 B2 C0 D0 := by
  have t0 : F C0 B0 D0 D1 D2 = -F C0 D0 B0 D1 D2 := h.s1 C0 B0 D0 D1 D2
  have t1 : F C0 D0 B0 D1 D2 = -F D0 C0 B0 D1 D2 := h.s0 C0 D0 B0 D1 D2
  have t2 : F D0 C0 B0 D1 D2 = -F D0 C0 D1 B0 D2 := h.s2 D0 C0 B0 D1 D2
  have t3 : F D0 C0 D1 B0 D2 = -F D0 D1 C0 B0 D2 := h.s1 D0 C0 D1 B0 D2
  have t4 : F D0 D1 C0 B0 D2 = -F D0 D1 C0 D2 B0 := h.s3 D0 D1 C0 B0 D2
  have t5 : F D0 D1 C0 D2 B0 = -F D0 D1 D2 C0 B0 := h.s2 D0 D1 C0 D2 B0
  have t6 : F D0 D1 D2 C0 B0 = -F B0 B1 B2 C0 D0 := h.bd D0 D1 D2 C0 B0 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, neg_neg, neg_neg, neg_neg]

private theorem eq1 : F C0 B0 B1 D1 D2 = F B0 B1 C0 D1 D2 := by
  have t0 : F C0 B0 B1 D1 D2 = -F B0 C0 B1 D1 D2 := h.s0 C0 B0 B1 D1 D2
  have t1 : F B0 C0 B1 D1 D2 = -F B0 B1 C0 D1 D2 := h.s1 B0 C0 B1 D1 D2
  rw [t0, t1, neg_neg]

private theorem eq2 : F C0 B0 B1 B2 D2 = -F B0 B1 B2 C0 D2 := by
  have t0 : F C0 B0 B1 B2 D2 = -F B0 C0 B1 B2 D2 := h.s0 C0 B0 B1 B2 D2
  have t1 : F B0 C0 B1 B2 D2 = -F B0 B1 C0 B2 D2 := h.s1 B0 C0 B1 B2 D2
  have t2 : F B0 B1 C0 B2 D2 = -F B0 B1 B2 C0 D2 := h.s2 B0 B1 C0 B2 D2
  rw [t0, t1, t2, neg_neg]

private theorem eq3 : F C0 C1 B1 D1 D2 = -F B1 B2 C0 C1 D1 := by
  have t0 : F C0 C1 B1 D1 D2 = -F C0 C1 D1 B1 D2 := h.s2 C0 C1 B1 D1 D2
  have t1 : F C0 C1 D1 B1 D2 = -F C0 D1 C1 B1 D2 := h.s1 C0 C1 D1 B1 D2
  have t2 : F C0 D1 C1 B1 D2 = -F D1 C0 C1 B1 D2 := h.s0 C0 D1 C1 B1 D2
  have t3 : F D1 C0 C1 B1 D2 = -F D1 C0 C1 D2 B1 := h.s3 D1 C0 C1 B1 D2
  have t4 : F D1 C0 C1 D2 B1 = -F D1 C0 D2 C1 B1 := h.s2 D1 C0 C1 D2 B1
  have t5 : F D1 C0 D2 C1 B1 = -F D1 D2 C0 C1 B1 := h.s1 D1 C0 D2 C1 B1
  have t6 : F D1 D2 C0 C1 B1 = -F B1 B2 C0 C1 D1 := h.bd D1 D2 C0 C1 B1 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, neg_neg, neg_neg, neg_neg]

private theorem eq4 : F C0 C1 B1 B2 D2 = F B1 B2 C0 C1 D2 := by
  have t0 : F C0 C1 B1 B2 D2 = -F C0 B1 C1 B2 D2 := h.s1 C0 C1 B1 B2 D2
  have t1 : F C0 B1 C1 B2 D2 = -F B1 C0 C1 B2 D2 := h.s0 C0 B1 C1 B2 D2
  have t2 : F B1 C0 C1 B2 D2 = -F B1 C0 B2 C1 D2 := h.s2 B1 C0 C1 B2 D2
  have t3 : F B1 C0 B2 C1 D2 = -F B1 B2 C0 C1 D2 := h.s1 B1 C0 B2 C1 D2
  rw [t0, t1, t2, t3, neg_neg, neg_neg]

private theorem eq5 : F C0 C1 C2 B2 D2 = -F B2 C0 C1 C2 D2 := by
  have t0 : F C0 C1 C2 B2 D2 = -F C0 C1 B2 C2 D2 := h.s2 C0 C1 C2 B2 D2
  have t1 : F C0 C1 B2 C2 D2 = -F C0 B2 C1 C2 D2 := h.s1 C0 C1 B2 C2 D2
  have t2 : F C0 B2 C1 C2 D2 = -F B2 C0 C1 C2 D2 := h.s0 C0 B2 C1 C2 D2
  rw [t0, t1, t2, neg_neg]

private theorem eq6 : F A1 C0 C1 D1 D2 = F B1 B2 C0 C1 D1 := by
  have t0 : F A1 C0 C1 D1 D2 = -F C0 A1 C1 D1 D2 := h.s0 A1 C0 C1 D1 D2
  have t1 : F C0 A1 C1 D1 D2 = -F C0 C1 A1 D1 D2 := h.s1 C0 A1 C1 D1 D2
  have t2 : F C0 C1 A1 D1 D2 = -F C0 C1 D1 A1 D2 := h.s2 C0 C1 A1 D1 D2
  have t3 : F C0 C1 D1 A1 D2 = -F C0 D1 C1 A1 D2 := h.s1 C0 C1 D1 A1 D2
  have t4 : F C0 D1 C1 A1 D2 = -F D1 C0 C1 A1 D2 := h.s0 C0 D1 C1 A1 D2
  have t5 : F D1 C0 C1 A1 D2 = -F D1 C0 C1 D2 A1 := h.s3 D1 C0 C1 A1 D2
  have t6 : F D1 C0 C1 D2 A1 = -F D1 C0 D2 C1 A1 := h.s2 D1 C0 C1 D2 A1
  have t7 : F D1 C0 D2 C1 A1 = -F D1 D2 C0 C1 A1 := h.s1 D1 C0 D2 C1 A1
  have t8 : F D1 D2 C0 C1 A1 = -F D1 D2 C0 C1 B1 := h.ab D1 D2 C0 C1 A1
  have t9 : F D1 D2 C0 C1 B1 = -F B1 B2 C0 C1 D1 := h.bd D1 D2 C0 C1 B1 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, neg_neg, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq7 : F A0 C0 C1 D1 D2 = -F B0 C0 C1 D1 D2 := by
  have t0 : F A0 C0 C1 D1 D2 = -F B0 C0 C1 D1 D2 := h.ab A0 C0 C1 D1 D2
  rw [t0]

private theorem eq8 : F A0 A1 C1 D1 D2 = -F B0 B1 C1 D1 D2 := by
  have t0 : F A0 A1 C1 D1 D2 = -F B0 B1 C1 D1 D2 := h.ab A0 A1 C1 D1 D2
  rw [t0]

private theorem eq9 : F A0 A1 C0 D1 D2 = -F B0 B1 C0 D1 D2 := by
  have t0 : F A0 A1 C0 D1 D2 = -F B0 B1 C0 D1 D2 := h.ab A0 A1 C0 D1 D2
  rw [t0]

private theorem eq10 : F A0 A1 C0 C1 D2 = -F B0 B1 C0 C1 D2 := by
  have t0 : F A0 A1 C0 C1 D2 = -F B0 B1 C0 C1 D2 := h.ab A0 A1 C0 C1 D2
  rw [t0]

private theorem eq11 : F A0 A1 C0 C1 D1 = 0 :=
  h.absent 2 A0 A1 C0 C1 D1 (by decide)

private theorem eq12 : F A0 B0 C0 C1 D1 = 0 :=
  h.absent 2 A0 B0 C0 C1 D1 (by decide)

private theorem eq13 : F B0 C0 D0 D1 D2 = F B0 B1 B2 C0 D0 := by
  have t0 : F B0 C0 D0 D1 D2 = -F C0 B0 D0 D1 D2 := h.s0 B0 C0 D0 D1 D2
  have t1 : F C0 B0 D0 D1 D2 = -F C0 D0 B0 D1 D2 := h.s1 C0 B0 D0 D1 D2
  have t2 : F C0 D0 B0 D1 D2 = -F D0 C0 B0 D1 D2 := h.s0 C0 D0 B0 D1 D2
  have t3 : F D0 C0 B0 D1 D2 = -F D0 C0 D1 B0 D2 := h.s2 D0 C0 B0 D1 D2
  have t4 : F D0 C0 D1 B0 D2 = -F D0 D1 C0 B0 D2 := h.s1 D0 C0 D1 B0 D2
  have t5 : F D0 D1 C0 B0 D2 = -F D0 D1 C0 D2 B0 := h.s3 D0 D1 C0 B0 D2
  have t6 : F D0 D1 C0 D2 B0 = -F D0 D1 D2 C0 B0 := h.s2 D0 D1 C0 D2 B0
  have t7 : F D0 D1 D2 C0 B0 = -F B0 B1 B2 C0 D0 := h.bd D0 D1 D2 C0 B0 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq14 : F A0 C0 D0 D1 D2 = -F B0 B1 B2 C0 D0 := by
  have t0 : F A0 C0 D0 D1 D2 = -F C0 A0 D0 D1 D2 := h.s0 A0 C0 D0 D1 D2
  have t1 : F C0 A0 D0 D1 D2 = -F C0 D0 A0 D1 D2 := h.s1 C0 A0 D0 D1 D2
  have t2 : F C0 D0 A0 D1 D2 = -F D0 C0 A0 D1 D2 := h.s0 C0 D0 A0 D1 D2
  have t3 : F D0 C0 A0 D1 D2 = -F D0 C0 D1 A0 D2 := h.s2 D0 C0 A0 D1 D2
  have t4 : F D0 C0 D1 A0 D2 = -F D0 D1 C0 A0 D2 := h.s1 D0 C0 D1 A0 D2
  have t5 : F D0 D1 C0 A0 D2 = -F D0 D1 C0 D2 A0 := h.s3 D0 D1 C0 A0 D2
  have t6 : F D0 D1 C0 D2 A0 = -F D0 D1 D2 C0 A0 := h.s2 D0 D1 C0 D2 A0
  have t7 : F D0 D1 D2 C0 A0 = -F D0 D1 D2 C0 B0 := h.ab D0 D1 D2 C0 A0
  have t8 : F D0 D1 D2 C0 B0 = -F B0 B1 B2 C0 D0 := h.bd D0 D1 D2 C0 B0 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq15 : F A0 B0 C0 D0 D2 = 0 :=
  h.absent 1 A0 B0 C0 D0 D2 (by decide)

private theorem eq16 : F A0 B0 C0 D0 D1 = 0 :=
  h.absent 2 A0 B0 C0 D0 D1 (by decide)

private theorem eq17 : F A2 C0 C1 C2 D2 = -F B2 C0 C1 C2 D2 := by
  have t0 : F A2 C0 C1 C2 D2 = -F B2 C0 C1 C2 D2 := h.ab A2 C0 C1 C2 D2
  rw [t0]

private theorem eq18 : F A2 B2 C1 C2 D2 = 0 :=
  h.absent 0 A2 B2 C1 C2 D2 (by decide)

private theorem eq19 : F A2 B2 C0 C2 D2 = 0 :=
  h.absent 1 A2 B2 C0 C2 D2 (by decide)

private theorem eq20 : F B2 C0 C1 D0 D1 = -F B0 B1 C0 C1 D2 := by
  have t0 : F B2 C0 C1 D0 D1 = -F C0 B2 C1 D0 D1 := h.s0 B2 C0 C1 D0 D1
  have t1 : F C0 B2 C1 D0 D1 = -F C0 C1 B2 D0 D1 := h.s1 C0 B2 C1 D0 D1
  have t2 : F C0 C1 B2 D0 D1 = -F C0 C1 D0 B2 D1 := h.s2 C0 C1 B2 D0 D1
  have t3 : F C0 C1 D0 B2 D1 = -F C0 D0 C1 B2 D1 := h.s1 C0 C1 D0 B2 D1
  have t4 : F C0 D0 C1 B2 D1 = -F D0 C0 C1 B2 D1 := h.s0 C0 D0 C1 B2 D1
  have t5 : F D0 C0 C1 B2 D1 = -F D0 C0 C1 D1 B2 := h.s3 D0 C0 C1 B2 D1
  have t6 : F D0 C0 C1 D1 B2 = -F D0 C0 D1 C1 B2 := h.s2 D0 C0 C1 D1 B2
  have t7 : F D0 C0 D1 C1 B2 = -F D0 D1 C0 C1 B2 := h.s1 D0 C0 D1 C1 B2
  have t8 : F D0 D1 C0 C1 B2 = -F B0 B1 C0 C1 D2 := h.bd D0 D1 C0 C1 B2 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq21 : F A2 C0 C1 D0 D1 = F B0 B1 C0 C1 D2 := by
  have t0 : F A2 C0 C1 D0 D1 = -F C0 A2 C1 D0 D1 := h.s0 A2 C0 C1 D0 D1
  have t1 : F C0 A2 C1 D0 D1 = -F C0 C1 A2 D0 D1 := h.s1 C0 A2 C1 D0 D1
  have t2 : F C0 C1 A2 D0 D1 = -F C0 C1 D0 A2 D1 := h.s2 C0 C1 A2 D0 D1
  have t3 : F C0 C1 D0 A2 D1 = -F C0 D0 C1 A2 D1 := h.s1 C0 C1 D0 A2 D1
  have t4 : F C0 D0 C1 A2 D1 = -F D0 C0 C1 A2 D1 := h.s0 C0 D0 C1 A2 D1
  have t5 : F D0 C0 C1 A2 D1 = -F D0 C0 C1 D1 A2 := h.s3 D0 C0 C1 A2 D1
  have t6 : F D0 C0 C1 D1 A2 = -F D0 C0 D1 C1 A2 := h.s2 D0 C0 C1 D1 A2
  have t7 : F D0 C0 D1 C1 A2 = -F D0 D1 C0 C1 A2 := h.s1 D0 C0 D1 C1 A2
  have t8 : F D0 D1 C0 C1 A2 = -F D0 D1 C0 C1 B2 := h.ab D0 D1 C0 C1 A2
  have t9 : F D0 D1 C0 C1 B2 = -F B0 B1 C0 C1 D2 := h.bd D0 D1 C0 C1 B2 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, neg_neg, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq22 : F B2 C0 C1 D1 D2 = -F B1 B2 C0 C1 D2 := by
  have t0 : F B2 C0 C1 D1 D2 = -F C0 B2 C1 D1 D2 := h.s0 B2 C0 C1 D1 D2
  have t1 : F C0 B2 C1 D1 D2 = -F C0 C1 B2 D1 D2 := h.s1 C0 B2 C1 D1 D2
  have t2 : F C0 C1 B2 D1 D2 = -F C0 C1 D1 B2 D2 := h.s2 C0 C1 B2 D1 D2
  have t3 : F C0 C1 D1 B2 D2 = -F C0 D1 C1 B2 D2 := h.s1 C0 C1 D1 B2 D2
  have t4 : F C0 D1 C1 B2 D2 = -F D1 C0 C1 B2 D2 := h.s0 C0 D1 C1 B2 D2
  have t5 : F D1 C0 C1 B2 D2 = -F D1 C0 C1 D2 B2 := h.s3 D1 C0 C1 B2 D2
  have t6 : F D1 C0 C1 D2 B2 = -F D1 C0 D2 C1 B2 := h.s2 D1 C0 C1 D2 B2
  have t7 : F D1 C0 D2 C1 B2 = -F D1 D2 C0 C1 B2 := h.s1 D1 C0 D2 C1 B2
  have t8 : F D1 D2 C0 C1 B2 = -F B1 B2 C0 C1 D2 := h.bd D1 D2 C0 C1 B2 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq23 : F A2 C0 C1 D1 D2 = F B1 B2 C0 C1 D2 := by
  have t0 : F A2 C0 C1 D1 D2 = -F C0 A2 C1 D1 D2 := h.s0 A2 C0 C1 D1 D2
  have t1 : F C0 A2 C1 D1 D2 = -F C0 C1 A2 D1 D2 := h.s1 C0 A2 C1 D1 D2
  have t2 : F C0 C1 A2 D1 D2 = -F C0 C1 D1 A2 D2 := h.s2 C0 C1 A2 D1 D2
  have t3 : F C0 C1 D1 A2 D2 = -F C0 D1 C1 A2 D2 := h.s1 C0 C1 D1 A2 D2
  have t4 : F C0 D1 C1 A2 D2 = -F D1 C0 C1 A2 D2 := h.s0 C0 D1 C1 A2 D2
  have t5 : F D1 C0 C1 A2 D2 = -F D1 C0 C1 D2 A2 := h.s3 D1 C0 C1 A2 D2
  have t6 : F D1 C0 C1 D2 A2 = -F D1 C0 D2 C1 A2 := h.s2 D1 C0 C1 D2 A2
  have t7 : F D1 C0 D2 C1 A2 = -F D1 D2 C0 C1 A2 := h.s1 D1 C0 D2 C1 A2
  have t8 : F D1 D2 C0 C1 A2 = -F D1 D2 C0 C1 B2 := h.ab D1 D2 C0 C1 A2
  have t9 : F D1 D2 C0 C1 B2 = -F B1 B2 C0 C1 D2 := h.bd D1 D2 C0 C1 B2 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, neg_neg, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq24 : F A2 B2 C1 D1 D2 = 0 :=
  h.absent 0 A2 B2 C1 D1 D2 (by decide)

private theorem eq25 : F B2 C0 D0 D1 D2 = F B0 B1 B2 C0 D2 := by
  have t0 : F B2 C0 D0 D1 D2 = -F C0 B2 D0 D1 D2 := h.s0 B2 C0 D0 D1 D2
  have t1 : F C0 B2 D0 D1 D2 = -F C0 D0 B2 D1 D2 := h.s1 C0 B2 D0 D1 D2
  have t2 : F C0 D0 B2 D1 D2 = -F D0 C0 B2 D1 D2 := h.s0 C0 D0 B2 D1 D2
  have t3 : F D0 C0 B2 D1 D2 = -F D0 C0 D1 B2 D2 := h.s2 D0 C0 B2 D1 D2
  have t4 : F D0 C0 D1 B2 D2 = -F D0 D1 C0 B2 D2 := h.s1 D0 C0 D1 B2 D2
  have t5 : F D0 D1 C0 B2 D2 = -F D0 D1 C0 D2 B2 := h.s3 D0 D1 C0 B2 D2
  have t6 : F D0 D1 C0 D2 B2 = -F D0 D1 D2 C0 B2 := h.s2 D0 D1 C0 D2 B2
  have t7 : F D0 D1 D2 C0 B2 = -F B0 B1 B2 C0 D2 := h.bd D0 D1 D2 C0 B2 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq26 : F A2 C0 D0 D1 D2 = -F B0 B1 B2 C0 D2 := by
  have t0 : F A2 C0 D0 D1 D2 = -F C0 A2 D0 D1 D2 := h.s0 A2 C0 D0 D1 D2
  have t1 : F C0 A2 D0 D1 D2 = -F C0 D0 A2 D1 D2 := h.s1 C0 A2 D0 D1 D2
  have t2 : F C0 D0 A2 D1 D2 = -F D0 C0 A2 D1 D2 := h.s0 C0 D0 A2 D1 D2
  have t3 : F D0 C0 A2 D1 D2 = -F D0 C0 D1 A2 D2 := h.s2 D0 C0 A2 D1 D2
  have t4 : F D0 C0 D1 A2 D2 = -F D0 D1 C0 A2 D2 := h.s1 D0 C0 D1 A2 D2
  have t5 : F D0 D1 C0 A2 D2 = -F D0 D1 C0 D2 A2 := h.s3 D0 D1 C0 A2 D2
  have t6 : F D0 D1 C0 D2 A2 = -F D0 D1 D2 C0 A2 := h.s2 D0 D1 C0 D2 A2
  have t7 : F D0 D1 D2 C0 A2 = -F D0 D1 D2 C0 B2 := h.ab D0 D1 D2 C0 A2
  have t8 : F D0 D1 D2 C0 B2 = -F B0 B1 B2 C0 D2 := h.bd D0 D1 D2 C0 B2 (by decide)
  rw [t0, t1, t2, t3, t4, t5, t6, t7, t8, neg_neg, neg_neg, neg_neg, neg_neg]

private theorem eq27 : F A2 B2 C0 D0 D2 = 0 :=
  h.absent 1 A2 B2 C0 D0 D2 (by decide)

private theorem relation0 : F B1 B2 C0 C1 D1 + F B0 C0 C1 D1 D2 - F B0 B1 C1 D1 D2 + F B0 B1 C0 D1 D2 - F B0 B1 C0 C1 D2 = 0 := by
  have z := h.closed A0 A1 C0 C1 D1 D2
  rw [(eq6 h), (eq7 h), (eq8 h), (eq9 h), (eq10 h), (eq11 h)] at z
  linarith only [z]

private theorem relation1 : 2 * F B0 C0 C1 D1 D2 + F A0 B0 C1 D1 D2 - F A0 B0 C0 D1 D2 + F A0 B0 C0 C1 D2 = 0 := by
  have z := h.closed A0 B0 C0 C1 D1 D2
  rw [(eq7 h), (eq12 h)] at z
  linarith only [z]

private theorem relation2 : 2 * F B0 B1 B2 C0 D0 + F A0 B0 D0 D1 D2 - F A0 B0 C0 D1 D2 = 0 := by
  have z := h.closed A0 B0 C0 D0 D1 D2
  rw [(eq13 h), (eq14 h), (eq15 h), (eq16 h)] at z
  linarith only [z]

private theorem relation3 : 2 * F B2 C0 C1 C2 D2 + F A2 B2 C0 C1 D2 - F A2 B2 C0 C1 C2 = 0 := by
  have z := h.closed A2 B2 C0 C1 C2 D2
  rw [(eq17 h), (eq18 h), (eq19 h)] at z
  linarith only [z]

private theorem relation4 : - 2 * F B0 B1 C0 C1 D2 + F A2 B2 C1 D0 D1 - F A2 B2 C0 D0 D1 + F A2 B2 C0 C1 D1 - F A2 B2 C0 C1 D0 = 0 := by
  have z := h.closed A2 B2 C0 C1 D0 D1
  rw [(eq20 h), (eq21 h)] at z
  linarith only [z]

private theorem relation5 : - 2 * F B1 B2 C0 C1 D2 - F A2 B2 C0 D1 D2 + F A2 B2 C0 C1 D2 - F A2 B2 C0 C1 D1 = 0 := by
  have z := h.closed A2 B2 C0 C1 D1 D2
  rw [(eq22 h), (eq23 h), (eq24 h)] at z
  linarith only [z]

private theorem relation6 : 2 * F B0 B1 B2 C0 D2 + F A2 B2 D0 D1 D2 - F A2 B2 C0 D1 D2 - F A2 B2 C0 D0 D1 = 0 := by
  have z := h.closed A2 B2 C0 D0 D1 D2
  rw [(eq25 h), (eq26 h), (eq27 h)] at z
  linarith only [z]

/-- The six shuffle terms in dimension two, after interchanging
the first two rows, have total mass at most 9/2. -/
theorem six : |F C0 B0 D0 D1 D2 - F C0 B0 B1 D1 D2 + F C0 B0 B1 B2 D2 + F C0 C1 B1 D1 D2 - F C0 C1 B1 B2 D2 + F C0 C1 C2 B2 D2| ≤ 9 / 2 * T := by
  rw [(eq0 h), (eq1 h), (eq2 h), (eq3 h), (eq4 h), (eq5 h)]
  obtain ⟨l0,u0⟩ := abs_le.mp (h.bound A0 B0 C0 C1 D2)
  obtain ⟨l1,u1⟩ := abs_le.mp (h.bound A0 B0 C1 D1 D2)
  obtain ⟨l2,u2⟩ := abs_le.mp (h.bound A0 B0 D0 D1 D2)
  obtain ⟨l3,u3⟩ := abs_le.mp (h.bound A2 B2 C0 C1 C2)
  obtain ⟨l4,u4⟩ := abs_le.mp (h.bound A2 B2 C0 C1 D0)
  obtain ⟨l5,u5⟩ := abs_le.mp (h.bound A2 B2 C1 D0 D1)
  obtain ⟨l6,u6⟩ := abs_le.mp (h.bound A2 B2 D0 D1 D2)
  obtain ⟨l7,u7⟩ := abs_le.mp (h.bound B0 B1 C1 D1 D2)
  apply abs_le.mpr
  constructor <;> linarith only [relation0 h, relation1 h, relation2 h, relation3 h, relation4 h, relation5 h, relation6 h, l0,u0, l1,u1, l2,u2, l3,u3, l4,u4, l5,u5, l6,u6, l7,u7]

end
end ProductVolume.Saving
