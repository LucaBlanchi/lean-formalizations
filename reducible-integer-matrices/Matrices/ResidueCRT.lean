module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section


namespace Matrices
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def residueCRTMap (q : ι → ℕ) (x : ZMod (∏ i,q i)) (i : ι) : ZMod (q i) :=
  ZMod.castHom (dvd_prod_of_mem q (mem_univ i)) (ZMod (q i)) x

omit [DecidableEq ι] in
@[simp] theorem residueCRTMap_intCast (q : ι → ℕ) (z : ℤ) (i : ι) :
    residueCRTMap q (z : ZMod (∏ i,q i)) i = (z : ZMod (q i)) :=
  map_intCast _ _

/-- The simultaneous residue map is bijective for pairwise coprime moduli. -/
theorem residueCRTMap_bijective (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) : Function.Bijective (residueCRTMap q) := by
  let (i : ι) : NeZero (q i) := ⟨hq i⟩
  let : NeZero (∏ i,q i) := ⟨prod_ne_zero_iff.mpr (fun i _ => hq i)⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro y
    let a := fun i => (y i).val
    let z := Nat.chineseRemainderOfFinset a q univ (fun i _ => hq i)
      (fun i _ j _ hij => hc hij)
    refine ⟨(z.val : ZMod (∏ i,q i)),?_⟩
    funext i
    change ZMod.castHom _ (ZMod (q i)) (z.val : ZMod (∏ i,q i)) = y i
    rw [map_natCast]
    have he := (ZMod.natCast_eq_natCast_iff z.val (a i) (q i)).mpr (z.property i (mem_univ i))
    simpa only [a,ZMod.natCast_zmod_val] using he
  · simp only [ZMod.card,Fintype.card_pi]

def residueCRTEquiv (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) : ZMod (∏ i,q i) ≃ ((i : ι) → ZMod (q i)) :=
  Equiv.ofBijective (residueCRTMap q) (residueCRTMap_bijective q hq hc)

def matrixCRTEquiv {α β : Type*} (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j)) :
    Matrix α β (ZMod (∏ i,q i)) ≃ ((i : ι) → Matrix α β (ZMod (q i))) where
  toFun A i j k := residueCRTEquiv q hq hc (A j k) i
  invFun A j k := (residueCRTEquiv q hq hc).symm (fun i => A i j k)
  left_inv A := by funext j k; exact (residueCRTEquiv q hq hc).symm_apply_apply _
  right_inv A := by
    funext i j k
    exact congrFun ((residueCRTEquiv q hq hc).apply_symm_apply (fun i => A i j k)) i

@[simp] theorem matrixCRTEquiv_intCast {α β : Type*} (q : ι → ℕ)
    (hq : ∀ i,q i ≠ 0) (hc : Pairwise fun i j => (q i).Coprime (q j))
    (A : Matrix α β ℤ) (i : ι) :
    matrixCRTEquiv q hq hc (A.map (Int.castRingHom (ZMod (∏ i,q i)))) i =
      A.map (Int.castRingHom (ZMod (q i))) := by
  ext j k
  exact residueCRTMap_intCast q (A j k) i

/-- The allowed residue tuples form an exact product under CRT. -/
def allowedMatrixCRTEquiv {α β : Type*} (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Set (Matrix α β (ZMod (q i)))) :
    {A : Matrix α β (ZMod (∏ i,q i)) // ∀ i,matrixCRTEquiv q hq hc A i ∈ a i} ≃
      ((i : ι) → a i) where
  toFun A i := ⟨matrixCRTEquiv q hq hc A.val i,A.property i⟩
  invFun A := ⟨(matrixCRTEquiv q hq hc).symm (fun i => (A i).val),by
    intro i
    rw [Equiv.apply_symm_apply]
    exact (A i).property⟩
  left_inv A := by
    apply Subtype.ext
    exact (matrixCRTEquiv q hq hc).symm_apply_apply _
  right_inv A := by
    funext i
    apply Subtype.ext
    exact congrFun ((matrixCRTEquiv q hq hc).apply_symm_apply (fun i => (A i).val)) i

theorem allowedMatrixCRT_card {α β : Type*} [Fintype α] [Fintype β]
    (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Finset (Matrix α β (ZMod (q i)))) :
    Nat.card {A : Matrix α β (ZMod (∏ i,q i)) //
      ∀ i,matrixCRTEquiv q hq hc A i ∈ a i} = ∏ i,(a i).card := by
  have he : Nat.card ((i : ι) → (a i : Set (Matrix α β (ZMod (q i))))) = ∏ i,(a i).card := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    exact Fintype.card_coe (a i)
  exact (Nat.card_congr (allowedMatrixCRTEquiv (α := α) (β := β) q hq hc
    (fun i => (a i : Set _)))).trans he

/-- The probability of simultaneous local restrictions multiplies exactly. -/
theorem allowedMatrixCRT_density {α β : Type*} [Fintype α] [Fintype β] (q : ι → ℕ) (hq : ∀ i,q i ≠ 0)
    (hc : Pairwise fun i j => (q i).Coprime (q j))
    (a : (i : ι) → Finset (Matrix α β (ZMod (q i))))
    {δ : ℝ} (hδ : ∀ i, (a i).card / (q i : ℝ)^((Fintype.card α*Fintype.card β)) ≤ δ) :
    (Nat.card {A : Matrix α β (ZMod (∏ i,q i)) //
      ∀ i,matrixCRTEquiv q hq hc A i ∈ a i} : ℝ) / (∏ i,q i : ℕ)^((Fintype.card α*Fintype.card β)) ≤
        δ^(Fintype.card ι) := by
  classical
  rw [allowedMatrixCRT_card q hq hc a]
  push_cast
  have he : (∏ i,(q i : ℝ))^((Fintype.card α*Fintype.card β)) = ∏ i,(q i : ℝ)^((Fintype.card α*Fintype.card β)) := by rw [prod_pow]
  rw [he,← prod_div_distrib]
  calc
    _ ≤ ∏ _i : ι,δ := prod_le_prod₀
      (fun i _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (fun i _ => hδ i)
    _ = _ := by simp

end
end Matrices
