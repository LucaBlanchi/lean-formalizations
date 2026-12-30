module

public import Proofs.Geo.Lattice

/-! Clearing denominators and removing common prime factors from a kernel vector. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {J G : Type} {s : ℕ}

variable [Fintype G]

lemma clear_denominators (x : G → ℚ) : ∃ (d : ℚ) (v : G → ℤ),
    d ≠ 0 ∧ ∀ i, (v i : ℚ) = d*x i := by
  let m := ∏ i, (x i).den
  have t (i : G) : (x i).den ∣ m := dvd_prod_of_mem _ (mem_univ i)
  choose n hn using t
  refine ⟨m,fun i => (n i : ℤ) * (x i).num,?_,?_⟩
  · exact Nat.cast_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _)
  intro i
  rw [hn i,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_comm (↑(x i).den : ℚ),
    mul_assoc,Rat.den_mul_eq_num]

lemma integral_kernel (M : Matrix J G ℤ) {x : G → ℚ} (t : rational M *ᵥ x = 0) (e : x ≠ 0) :
    ∃ v : G → ℤ, M *ᵥ v = 0 ∧ v ≠ 0 := by
  obtain ⟨d,v,p,h⟩ := clear_denominators x
  refine ⟨v,?_,?_⟩
  · funext i
    apply Int.cast_injective (α:=ℚ)
    have f := congrFun (congrArg (fun y : J → ℚ => d • y) t) i
    simpa [rational,mulVec,dotProduct,h,smul_eq_mul,mul_sum,mul_left_comm d] using f
  intro b
  apply e
  funext i
  exact (mul_eq_zero.mp (by simpa [b] using (h i).symm : d*x i = 0)).resolve_left p

lemma primitive_kernel (M : Matrix J G ℤ) {p : ℕ} (q : p.Prime)
    {v : G → ℤ} (h : M *ᵥ v = 0) (e : v ≠ 0) :
    ∃ y : G → ℤ, M *ᵥ y = 0 ∧ ∃ i, ¬ (p:ℤ) ∣ y i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e
  let P (n : ℕ) := ∃ x : G → ℤ, M *ᵥ x = 0 ∧ x j ≠ 0 ∧ (x j).natAbs = n
  have g : ∃ n, P n := ⟨_,v,h,hj,rfl⟩
  obtain ⟨x,u,t,b⟩ := Nat.find_spec g
  refine ⟨x,u,?_⟩
  by_contra! a
  choose y f using a
  have hy : y j ≠ 0 := right_ne_zero_of_mul (show (p:ℤ)*y j ≠ 0 from (f j) ▸ t)
  have w : x = (p:ℤ) • y := funext f
  rw [w,mulVec_smul] at u
  have z : M *ᵥ y = 0 := (smul_eq_zero.mp u).resolve_left (Int.natCast_ne_zero.mpr q.ne_zero)
  have r := Nat.find_min' g (show P (y j).natAbs from ⟨y,z,hy,rfl⟩)
  rw [←b,f j,Int.natAbs_mul,Int.natAbs_natCast] at r
  exact (lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hy) q.one_lt).not_ge r

lemma rank_primitive [Fintype J] (M : Matrix J G ℤ) {p : ℕ} (q : p.Prime)
    (h : ∀ v : G → ℤ, M *ᵥ v = 0 → ∀ i, (p:ℤ) ∣ v i) :
    (rational M).rank = Fintype.card G := by
  have b : Function.Injective (rational M).mulVecLin := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v t
    by_contra e
    obtain ⟨x,u,w⟩ := integral_kernel M t e
    obtain ⟨y,r,i,f⟩ := primitive_kernel M q u w
    exact f (h y r i)
  rw [rank,LinearMap.finrank_range_of_inj b,finrank_pi]

end CyclicBar.Geo
