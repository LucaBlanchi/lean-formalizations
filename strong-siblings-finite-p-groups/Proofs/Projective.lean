module
public import Proofs.Data
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)

open Matrix
abbrev GL2 (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) (ZMod p)
def bound (p : ℕ) := p * (p^2-1)

theorem scalar_entry (a : (ZMod p)ˣ) (i j : Fin 2) :
    (GeneralLinearGroup.scalar (Fin 2) a : Matrix (Fin 2) (Fin 2) (ZMod p)) i j =
      if i = j then a.val else 0 := by
  change (Matrix.scalar (Fin 2) (a : ZMod p)) i j = _
  simp [Matrix.diagonal_apply]

theorem card_quot : Nat.card (GL2 p ⧸ Subgroup.center (GL2 p)) = bound p := by
  let f : (ZMod p)ˣ →* GL2 p := GeneralLinearGroup.scalar (Fin 2)
  have he : Function.Injective f := by
    intro a b h
    apply Units.ext
    have H := congrArg (fun M : GL2 p => M.val 0 0) h
    simpa [f,scalar_entry] using H
  have hc : Nat.card (Subgroup.center (GL2 p)) = p-1 := by
    rw [GeneralLinearGroup.center_eq_range_scalar,
      ← Nat.card_congr (Equiv.ofBijective f.rangeRestrict
        ⟨fun a b h => he (congrArg Subtype.val h),f.rangeRestrict_surjective⟩),
      Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p-1 by have := (Fact.out : p.Prime).one_lt; omega)
  rw [← hc,← Subgroup.index_eq_card,Subgroup.card_mul_index,hc]
  rw [Matrix.card_GL_field, Fin.prod_univ_two]
  simp only [ZMod.card,Fin.val_zero,Fin.val_one,pow_zero,pow_one,bound]
  rw [pow_two,show p*p-p = (p-1)*p by rw [Nat.sub_mul,one_mul]]
  ring

theorem scalar_power (A : GL2 p) :
    ∃ a : (ZMod p)ˣ, A ^ bound p = GeneralLinearGroup.scalar (Fin 2) a := by
  have h : A ^ bound p ∈ Subgroup.center (GL2 p) := by
    rw [← QuotientGroup.eq_one_iff,← card_quot]
    change QuotientGroup.mk' _ (A ^ _) = 1
    rw [map_pow]; exact pow_card_eq_one'
  rw [GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm⟩

abbrev iota (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] := algebraMap (ZMod p) K
def entry (A : GL2 p) (x : K) (i : Fin 2) := iota p K (A.val i 0) + iota p K (A.val i 1) * x

theorem entry_mul (A B : GL2 p) (x : K) (i : Fin 2) :
    entry (A*B) x i = iota p K (A.val i 0) * entry B x 0 + iota p K (A.val i 1) * entry B x 1 := by
  change iota p K ((A.val*B.val) i 0) + iota p K ((A.val*B.val) i 1) * x = _
  simp [entry,iota,Matrix.mul_apply,Fin.sum_univ_two]; ring

theorem period (σ : K ≃ₐ[ZMod p] K) (x : K) (A : GL2 p)
    (h : entry A x 0 ≠ 0) (he : entry A x 1 = entry A x 0 * σ x) :
    (σ ^ bound p) x = x := by
  have H (n : ℕ) :
      entry (A^n) x 0 ≠ 0 ∧ entry (A^n) x 1 = entry (A^n) x 0 * ((σ^n) x) := by
    induction n with
    | zero =>
      simp [entry,iota]
    | succ n ih =>
      have hh (i : Fin 2) : entry (A^(n+1)) x i =
          entry (A^n) x 0 * (σ^n) (entry A x i) := by
        rw [pow_succ',entry_mul,ih.2]
        simp only [entry,iota,map_add,map_mul,AlgEquiv.commutes]
        ring
      rw [hh,hh,he,map_mul,pow_succ σ,AlgEquiv.mul_apply,mul_assoc]
      exact ⟨mul_ne_zero ih.1 ((map_ne_zero _).mpr h),rfl⟩
  obtain ⟨a,ha⟩ := scalar_power A
  have h1 := (H (bound p)).2
  rw [ha] at h1
  simp only [entry,scalar_entry] at h1
  simp [iota] at h1
  simpa using h1.symm

