module

public import Proofs.Tables
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical

variable {Q : Type} [Group Q] [Finite Q] {m b : ℕ}

def limit (Q : Type) (b : ℕ) := (b+1) ^ Nat.card (Tables Q b)

/-- A split quotient killing the factor set. The part left in the original
extension has order bounded in terms of the size and number of possible tables. -/
structure Trim (A : Act Q) (m b : ℕ) (c : Q → Q → A) where
  ι : Type
  [idx : Fintype ι]
  U : ι → Act Q
  killed : ∀ i, (U i).Killed m
  size : ∀ i, Nat.card (U i) ≤ b
  d : A →* pi U
  j : pi U →* A
  dr : A.Respects (pi U) d
  jr : (pi U).Respects A j
  dj : ∀ x, d (j x) = x
  kill : ∀ p q, d (c p q) = 1
  bound : Nat.card d.ker ≤ limit Q b
attribute [instance] Trim.idx

omit [Finite Q] in
lemma card_bound {I : Type} [Fintype I] (U : I → Act Q)
    (hu : ∀ i, Nat.card (U i) ≤ b) {n : ℕ} (hn : Nat.card I ≤ n) :
    Nat.card (∀ i, U i) ≤ (b+1)^n := by
  let _ (i : I) := Fintype.ofFinite (U i).M
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  apply le_trans (b := ∏ _i : I, (b+1))
  · exact Finset.prod_le_prod fun i _ =>
      by rw [← Nat.card_eq_fintype_card]; exact Nat.le_succ_of_le (hu i)
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (by omega) hn

set_option maxHeartbeats 800000 in
theorem trim (A : Act Q) (h : A.Killed m) (c : Q → Q → A)
    (hb : ∀ U : Act Q, U.Killed m → U.Indec → Nat.card U ≤ b) :
    Nonempty (Trim A m b c) := by
  let _ := Fintype.ofFinite Q
  obtain ⟨p⟩ := pieces A h
  let a (i : p.ι) := (proj p.U i).comp p.e.toMonoidHom
  have ha (i : p.ι) : A.Respects (p.U i) (a i) := (proj_resp p.U i).comp p.resp
  have size (i : p.ι) := hb (p.U i) (p.killed i) (p.ind i)
  let t (i : p.ι) := (p.U i).code (size i) (fun q r => a i (c q r))
  let J := Set.range t
  let k (i : p.ι) : J := ⟨t i,i,rfl⟩
  let rep (v : J) := v.2.choose
  have hr (v : J) : k (rep v) = v := Subtype.ext v.2.choose_spec
  let i₀ (i : p.ι) := rep (k i)
  let I := {i : p.ι // i₀ i ≠ i}
  let U (i : I) := p.U i.1
  have same (i : I) := code_eq (A := p.U (i₀ i.val)) (B := p.U i.val)
    (h := size _) (h' := size _)
    (c := fun q r => a (i₀ i.val) (c q r)) (c' := fun q r => a i.val (c q r))
    (congrArg Subtype.val (hr (k i.val)))
  let e (i : I) := (same i).choose
  let d : A →* pi U := {
    toFun x i := a i.val x / e i (a (i₀ i.val) x)
    map_one' := by
      funext i
      change a i.val 1 / e i (a (i₀ i.val) 1) = 1
      rw [map_one,map_one,map_one,div_self']
    map_mul' x y := by
      funext i
      exact (map_mul (a i.val / (e i).toMonoidHom.comp (a (i₀ i.val))) x y) }
  let s (x : pi U) (i : p.ι) : p.U i := if h : i₀ i ≠ i then x ⟨i,h⟩ else 1
  have s0 (x : pi U) (i : p.ι) : s x (i₀ i) = 1 := by
    have hh : i₀ (i₀ i) = i₀ i := congrArg rep (hr (k i))
    simp [s,hh]
  let l : pi U →* pi p.U := {
    toFun := s
    map_one' := by
      funext i
      change s 1 i = 1
      unfold s
      split <;> rfl
    map_mul' x y := by
      funext i
      change s (x*y) i = s x i * s y i
      unfold s
      split
      · rfl
      · rw [one_mul] }
  have hl : (pi U).Respects (pi p.U) l := by
    intro q x
    funext i
    change s ((pi U).ρ q x) i = (p.U i).ρ q (s x i)
    unfold s
    split
    · rfl
    · rw [map_one]
  let j := p.e.symm.toMonoidHom.comp l
  have aj (x : pi U) (i : p.ι) : a i (j x) = s x i := congrFun (p.e.apply_symm_apply (s x)) i
  refine ⟨⟨I,U,fun i => p.killed i.val,fun i => size i.val,d,j,?_,p.resp.symm.comp hl,?_,?_,?_⟩⟩
  · intro q x
    funext i
    change a i.val (A.ρ q x) / e i (a (i₀ i.val) (A.ρ q x)) =
      (U i).ρ q (a i.val x / e i (a (i₀ i.val) x))
    rw [ha,ha,map_div]
    exact congrArg (fun y => (U i).ρ q (a i.val x) / y) ((same i).choose_spec.1 q _)
  · intro x
    funext i
    change a i.val (j x) / e i (a (i₀ i.val) (j x)) = x i
    rw [aj,aj,s0,map_one,div_one]
    exact dite_eq_left i.2
  · intro q r
    funext i
    change a i.val (c q r) / e i (a (i₀ i.val) (c q r)) = 1
    exact div_eq_one.mpr ((same i).choose_spec.2 q r).symm
  · let V (v : J) := p.U (rep v)
    let w (x : d.ker) (v : J) : V v := a (rep v) x.val
    have key (x : d.ker) (i : I) : a i.val x.val = e i (a (i₀ i.val) x.val) :=
      div_eq_one.mp (congrFun (MonoidHom.mem_ker.mp x.2) i)
    have hw : Function.Injective w := by
      intro x y he
      apply Subtype.ext
      apply p.e.injective
      funext i
      change a i x.val = a i y.val
      have ht : a (i₀ i) x.val = a (i₀ i) y.val := congrFun he (k i)
      by_cases hi : i₀ i = i
      · rwa [hi] at ht
      exact (key x ⟨i,hi⟩).trans ((congrArg (e ⟨i,hi⟩) ht).trans (key y ⟨i,hi⟩).symm)
    let _ := Fintype.ofFinite J
    exact (Nat.card_le_card_of_injective w hw).trans (card_bound V (fun v => size (rep v))
      (Nat.card_le_card_of_injective (fun v : J => v.val) Subtype.val_injective))

end TwoProfiles.Tests.Act
