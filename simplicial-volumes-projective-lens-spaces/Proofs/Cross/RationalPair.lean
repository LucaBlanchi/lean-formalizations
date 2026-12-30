module

public import Proofs.Cross.PairBounds

/-! Rational mass bounds for both integral orientations of the product. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma based_le (p : ℕ) [Fact p.Prime] {z : Sc ℤ X n}
    {w : Sc ℚ_[p] X n} (g : Rep (coeff (Int.castRingHom ℚ_[p]) z) w) :
    basedVolume p z ≤ size w := by
  unfold basedVolume
  refine csInf_le ?_ ⟨_,g,rfl⟩
  exact ⟨0,fun _ ⟨x,_,e⟩ => e ▸ sum_nonneg fun _ _ => norm_nonneg _⟩

lemma size_incl (z : Sc ℤ_[p] X n) : size (coeff (incl p) z) ≤ size z :=
  (sum_le_sum_of_subset_of_nonneg (coeff_support (incl p) z) (f:=fun i => ‖z i‖)
    (fun _ _ _ => norm_nonneg _))

lemma small_three (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    ∃ c : Sc ℚ_[p] (Odd (p^a) 1) 4, Rep (oddClass _ _) c ∧
      size c ≤ 15*Real.logb 2 p + 1 := by
  obtain ⟨w,g,h⟩ : ∃ w : Sc ℤ_[p] (Odd (p^a) 1) 4, Basis Set.univ w ∧
      size w ≤ 15*Real.logb 2 p + 1 := by
    by_contra! t
    have d := le_nv (r:=p^a) (k:=1) (D:=ℤ_[p]) (fun x e => (t x e).le)
    have j := (three_growth p a 1 ha (by decide)).2.2.2
    linarith
  obtain ⟨u,t,e⟩ := g.units (odd_basis _ _)
  have f : Rep (oddClass (p^a) 1) (u • w) :=
    ⟨(g.mul t).2.1,by simpa using e.smul (-1:ℤ_[p])⟩
  have v := rep_coeff (incl p) f
  rw [coeff_oddClass,coeff_smul] at v
  refine ⟨_,v,?_⟩
  have q : ‖incl p u‖ = 1 := PadicInt.isUnit_iff.mp t
  rw [size_scalar,q,one_mul]
  exact (size_incl _).trans h

lemma size_nonneg {D : Type} [NormedCommRing D] (z : Sc D X n) : 0 ≤ size z :=
  sum_nonneg fun _ _ => norm_nonneg _

def rationalBound (p k : ℕ) : ℝ := p * (15*Real.logb 2 p+1) * (pairDim k 1).choose 3

lemma ex_rational (p k : ℕ) [Fact p.Prime] (ha : 0 < a)
    {w : Sc ℤ (ExampleP p k a) (pairDim k 1+1)} (g : Basis Set.univ w) :
    basedVolume p w ≤ rationalBound p k := by
  obtain ⟨x,h,l⟩ := rational_upper (p:=p) p k
  rw [Padic.norm_p,inv_inv] at l
  obtain ⟨y,e,d⟩ := small_three p ha
  have q := rep_join (rfl : 2*k+1+(2*1+1) = 2*k+3+1) (odd_basis _ _).2.1 h e
  have t : Rep (coeff (Int.castRingHom ℚ_[p]) (pairClass p k (p^a) 1)) (joinChains _ x y) :=
    by rw [pair_class_change];exact q
  obtain ⟨u,s,v⟩ := (ex_basis p k ha).units g
  have j := sign_move s v t
  exact (based_le p j.1).trans (j.2.le.trans ((size_join _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul l d (size_nonneg y) (by positivity))
      (by positivity))))

end CyclicBar.Geo
