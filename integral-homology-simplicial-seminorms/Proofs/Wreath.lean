module

public import Proofs.Digits
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

namespace ZeroSeminorm
namespace Digits

open scoped commutatorElement
open SemidirectProduct Multiplicative

variable {L P : Type*} [Group L] [Group P]

def shift (L : Type*) [Group L] : Multiplicative ℤ →* MulAut (ℤ → L) where
  toFun := fun k => {
    toFun := fun f j => f (j-k.toAdd)
    invFun := fun f j => f (j+k.toAdd)
    left_inv := fun f => funext (fun j => by simp)
    right_inv := fun f => funext (fun j => by simp)
    map_mul' := fun _ _ => rfl
  }
  map_one' := by ext f j; change f (j-0) = f j; rw [sub_zero]
  map_mul' := by
    intro k l
    ext f j
    change f (j-(k.toAdd+l.toAdd)) = f (j-k.toAdd-l.toAdd)
    rw [sub_add_eq_sub_sub]

abbrev Wreath (L : Type*) [Group L] := (ℤ → L) ⋊[shift L] Multiplicative ℤ

def diagonal (L : Type*) [Group L] : L →* Wreath L :=
  inl.comp { toFun := fun x _ => x, map_one' := rfl, map_mul' := fun _ _ => rfl }

def block (v : ℤ → L) : ℕ → ℤ → L
  | 0 => 1
  | n+1 => block v n * (shift L (ofAdd (n:ℤ))) v

theorem block_eval {v : ℤ → L} {a : L} {p m : ℤ} (hm : 0 < m)
    (hv : ∀ j, v j = if j ≡ p [ZMOD m] then a else 1)
    (j : ℤ) (n : ℕ) (hn : (n:ℤ) ≤ m) :
    block v n j = if (j-p)%m < n then a else 1 := by
  induction n with
  | zero =>
    simp [block,not_lt.mpr (Int.emod_nonneg (j-p) hm.ne')]
  | succ n ih =>
    rw [block,Pi.mul_apply,ih (by omega)]
    change _ * v (j-n) = _
    have hi : j - n ≡ p [ZMOD m] ↔ (j-p)%m = (n:ℤ) := by
      have he := Int.emod_eq_of_lt (Int.natCast_nonneg n) (show (n:ℤ) < m by omega)
      constructor
      · intro h
        have h' := h.sub_left j
        rw [sub_sub_cancel] at h'
        exact Eq.trans (show (j-p)%m = (n:ℤ)%m from h'.symm) he
      · intro h
        have h' : (n:ℤ) ≡ j-p [ZMOD m] := he.trans h.symm
        simpa only [sub_sub_cancel] using h'.sub_left j
    rw [hv]
    simp only [hi]
    split_ifs <;> first | omega | simp_all

theorem translate {K : Subgroup (Wreath L)} {v : ℤ → L} (hs : inr (ofAdd 1) ∈ K)
    (hv : inl v ∈ K) (j : ℤ) : inl (shift L (ofAdd j) v) ∈ K := by
  have hj : inr (ofAdd j) ∈ K := by
    have hh := K.zpow_mem hs j
    rw [← map_zpow,← ofAdd_zsmul,smul_eq_mul,mul_one] at hh
    exact hh
  rw [inl_aut,map_inv]
  exact K.mul_mem (K.mul_mem hj hv) (K.inv_mem hj)

theorem block_mem {K : Subgroup (Wreath L)} {v : ℤ → L} (hs : inr (ofAdd 1) ∈ K)
    (hv : inl v ∈ K) (n : ℕ) : inl (block v n) ∈ K := by
  induction n with
  | zero => rw [block,map_one]; exact K.one_mem
  | succ n ih => rw [block,map_mul]; exact K.mul_mem ih (translate hs hv n)

def generated (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) : Subgroup (Wreath L) :=
  Subgroup.closure {inr (ofAdd 1), inl (letters b hb z t)}

theorem diagonal_mem (b : ℤ) (hb : 5 ≤ b) (z t : ℕ → L) (n : ℕ) :
    diagonal L ⁅t n,z n⁆ ∈ generated b hb z t := by
  let K := generated b hb z t
  let f := letters b hb z t
  have hs : inr (ofAdd 1) ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hf : inl f ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let v := ⁅f,shift L (ofAdd (b^n)) f⁆
  have hv : inl v ∈ K := by
    have h := translate hs hf (b^n)
    simp only [v,commutatorElement_def,map_mul,map_inv]
    exact K.mul_mem (K.mul_mem (K.mul_mem hf h) (K.inv_mem hf)) (K.inv_mem h)
  let m := b^(n+1)
  have hm : 0 < m := pow_pos (by omega) _
  have he : block v m.toNat = fun _ => ⁅t n,z n⁆ := by
    funext j
    rw [block_eval (v := v) (p := position b n) (a := ⁅t n,z n⁆) hm
      (fun q => pulse b hb z t q n) j m.toNat (by omega),Int.toNat_of_nonneg hm.le,
      ite_eq_left (Int.emod_lt_of_pos _ hm)]
  change inl (fun _ => ⁅t n,z n⁆) ∈ K
  rw [← he]
  exact block_mem hs hv _

/-- In a full wreath product the diagonal is made of commutators. This
avoids HNN extensions in the proof of the countable reduction. -/
theorem commutator_diag (p : P) :
    ⁅(inr (ofAdd 1) : Wreath P),inl (fun j : ℤ => p^(-j))⁆ = diagonal P p := by
  let f := fun j : ℤ => p^(-j)
  change ⁅(inr (ofAdd 1) : Wreath P),inl f⁆ = inl (fun _ => p)
  rw [commutatorElement_def,← map_inv,← inl_aut,← map_inv,← map_mul]
  congr 1
  funext j
  change p ^ (-(j-1)) * (p ^ (-j))⁻¹ = p
  rw [← zpow_neg, ← zpow_add,show -(j-1) + - -j = 1 by ring,zpow_one]

abbrev FTwo := FreeGroup Bool

def diag2 (P : Type*) [Group P] : P →* Wreath (Wreath P) :=
  (diagonal (Wreath P)).comp (diagonal P)

theorem diag2_injective (P : Type*) [Group P] : Function.Injective (diag2 P) := by
  intro x y he
  exact congrArg (fun z : Wreath (Wreath P) => (z.left 0).left 0) he

/-- Two generators whose subgroup contains every doubly diagonal element. -/
theorem two_generators (P : Type*) [Group P] [Countable P] :
    ∃ φ : FTwo →* Wreath (Wreath P), ∀ p : P, diag2 P p ∈ φ.range := by
  obtain ⟨e,he⟩ := exists_surjective_nat P
  let z : ℕ → Wreath P := fun n => inl (fun j : ℤ => (e n)^(-j))
  let t : ℕ → Wreath P := fun _ => inr (ofAdd 1)
  let f : Bool → Wreath (Wreath P) := fun c =>
    if c then inr (ofAdd 1) else inl (letters 5 le_rfl z t)
  let φ := FreeGroup.lift f
  have h : generated 5 le_rfl z t ≤ φ.range := by
    apply (Subgroup.closure_le _).mpr
    rintro g (hg|hg)
    · exact MonoidHom.mem_range.mpr ⟨FreeGroup.of true, FreeGroup.lift_apply_of.trans hg.symm⟩
    · exact MonoidHom.mem_range.mpr ⟨FreeGroup.of false, FreeGroup.lift_apply_of.trans
        (show _ = g from (Set.mem_singleton_iff.mp hg).symm)⟩
  refine ⟨φ,fun p => ?_⟩
  obtain ⟨n,rfl⟩ := he p
  change diagonal _ (diagonal P (e n)) ∈ _
  rw [← commutator_diag (e n)]
  exact h (diagonal_mem 5 le_rfl z t n)

end Digits
end ZeroSeminorm
