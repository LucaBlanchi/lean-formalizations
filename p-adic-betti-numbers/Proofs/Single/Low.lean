module

public import Proofs.Single.High

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {p s : ℕ} [hp : Fact p.Prime]

def slope (j : ℕ) (g : Layer p s) : Resid p s := g.x+j*g.y

omit hp in
@[simp] theorem slope_mul (j : ℕ) (a b : Layer p s) : slope j (a*b) = slope j a + slope j b := by
  simp [slope]; ring

omit hp in
@[simp] theorem slope_inv (j : ℕ) (a : Layer p s) : slope j a⁻¹ = -slope j a := by
  simp [slope]; ring

def parallel (p s i j : ℕ) : Subgroup (Layer p s) where
  carrier := {g | (p:Resid p s)^i ∣ slope j g}
  one_mem' := by simp [slope]
  mul_mem' := by
    intro x y hx hy
    change _ ∣ slope j _
    rw [slope_mul]; exact dvd_add hx hy
  inv_mem' := by
    intro x hx
    change _ ∣ slope j _
    rw [slope_inv]; exact dvd_neg.mpr hx

theorem parallel_index {i : ℕ} (hi : i ≤ s) (j : ℕ) :
    (parallel p s i j).index = p^i := by
  let c := ZMod.castHom (Nat.pow_dvd_pow p hi) (Resid p i)
  let F (a : Layer p s) := c (slope j a)
  have he (x y : Layer p s) : x⁻¹*y ∈ parallel p s i j ↔ F x = F y := by
    change _ ∣ slope j _ ↔ _
    rw [reduce_zero hi,slope_mul,slope_inv,map_add,map_neg,neg_add_eq_zero]
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨z,hz⟩ := ZMod.castHom_surjective (Nat.pow_dvd_pow p hi) x
    exact ⟨Heis.X z,by simp only [F,slope,Heis.X,mul_zero,add_zero]; exact hz⟩
  rw [index_eq _ F hs he,Nat.card_zmod]

def low (p s i j : ℕ) : Slice (Layer p s) :=
  ⟨parallel p s (i+1) j,parallel p s i j,
    fun _ h => (pow_dvd_pow _ (Nat.le_succ i)).trans h⟩

theorem low_index {i : ℕ} (hi : i+1 ≤ s) (j : ℕ) :
    (low p s i j).fine.index - (low p s i j).coarse.index = (p-1)*p^i := by
  change (parallel p s (i+1) j).index - (parallel p s i j).index = _
  rw [parallel_index hi,parallel_index (show i ≤ s by omega),pow_succ',Nat.sub_mul,one_mul]

omit hp in
theorem high_low (r i j : ℕ) (q : Layer p s) : clash (high p s r) (low p s i j) q := by
  apply high_meet
  intro z _
  refine ⟨0,?_⟩
  change _ ∣ slope j _
  simp [slope_mul,slope_inv,show slope j (⟨0,0,z⟩ : Layer p s) = 0 by simp [slope]]

theorem low_low {i j k l : ℕ} (hj : j < p) (hl : l < p)
    (h : i > k ∨ j ≠ l) : clash (low p s i j) (low p s k l) 1 := by
  intro u hu
  have he : ∃ t : Layer p s, slope j t = slope j u ∧ (p:Resid p s)^(k+1) ∣ slope l t := by
    rcases h with hik|hjl
    · refine ⟨Heis.X (slope j u),by simp [slope,Heis.X],?_⟩
      rw [show slope l (Heis.X (slope j u)) = slope j u by simp [slope,Heis.X]]
      exact (pow_dvd_pow _ hik).trans hu
    obtain ⟨y,hy⟩ : (j:Resid p s) - l ∣ slope j u := (digit_unit (s := s) hj hl hjl).dvd
    refine ⟨⟨-(l:Resid p s)*y,y,0⟩,?_,?_⟩
    · rw [hy]; simp only [slope]; ring
    simp [slope]
  obtain ⟨t,ht,ht'⟩ := he
  refine ⟨t,?_,by rw [inv_one,one_mul,mul_one]; exact ht',?_⟩
  · change _ ∣ slope j _
    simp [ht]
  intro x hx
  change _ ∣ slope j _
  rw [slope_mul,slope_inv,slope_mul,add_comm (slope j t),add_assoc,add_neg_cancel,add_zero]
  exact hx

end PadicBetti.Single
