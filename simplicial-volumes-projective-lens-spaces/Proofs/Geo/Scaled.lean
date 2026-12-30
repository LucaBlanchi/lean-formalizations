module

public import Proofs.Geo.PacketsTest

/-! Scaling and descent from the p-adic field to the p-adic integers. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def Rep (z c : Sc A X n) := Cycle c ∧ Fills Set.univ (c-z)

def LeastRep (D : Type) [NormedCommRing D] {X : Type} [TopologicalSpace X]
    {n : ℕ} (z : Sc D X n) (t : ℝ) :=
  (∃ c, Rep z c ∧ size c = t) ∧ ∀ c, Rep z c → t ≤ size c

lemma rep_test {z c : Sc A (Lens h) (2*k+2)} (p : Rep z c) (e : Fin k → Bool) :
    (↑r : A) ∣ pair h _ (tests e) c - pair h _ (tests e) z := by
  obtain ⟨a,_,t⟩ := p.2
  rw [←map_sub,←t,pair_bd,pair_sum]
  exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_right (tests_closed e _ (read_length x)) _

lemma rep_unique {z c : Sc A X n} (g : Basis Set.univ z) {a b : A}
    (p : Rep (a • z) c) (q : Rep (b • z) c) : a = b := by
  apply sub_eq_zero.mp
  apply g.2.2.2
  simpa only [sub_smul,sub_sub_sub_cancel_left] using q.2.sub p.2

lemma rep_smul {z c : Sc A X (n+1)} (a : A) (p : Rep z c) : Rep (a • z) (a • c) := by
  have t : bd c = 0 := p.1
  refine ⟨?_,by simpa only [smul_sub] using p.2.smul a⟩
  change bd _ = 0
  rw [map_smul,t,smul_zero]

lemma rep_coeff {B : Type} [CommRing B] (φ : A →+* B)
    {z c : Sc A X (n+1)} (p : Rep z c) : Rep (coeff φ z) (coeff φ c) := by
  have t : bd c = 0 := p.1
  refine ⟨?_,by simpa only [map_sub] using coeff_fills φ p.2⟩
  change bd _ = 0
  rw [←coeff_bd,t,map_zero]

lemma rep_pull {B : Type} [CommRing B] (φ : A →+* B) (v : Function.Injective φ)
    {z c : Sc A X (n+1)} (g : Basis Set.univ z) (f : Basis Set.univ (coeff φ z))
    (a : A) (p : Rep (φ a • coeff φ z) (coeff φ c)) : Rep (a • z) c := by
  have t : bd c = 0 := by
    have d : bd (coeff φ c) = 0 := p.1
    rw [←coeff_bd] at d
    ext x
    apply v
    rw [←coeff_apply,d]
    simp
  obtain ⟨b,e⟩ := g.2.2.1 c (inside_univ c) t
  have u : Rep (b • z) c := ⟨t,e⟩
  have w := rep_coeff φ u
  rw [coeff_smul] at w
  exact v (rep_unique f w p) ▸ u

lemma norm_size {D : Type} [NormedCommRing D] (c : Sc D X n) (x : Sing X n) :
    ‖c x‖ ≤ size c := by
  by_cases e : x ∈ c.support
  · exact single_le_sum (f:=fun i => ‖c i‖) (fun _ _ => norm_nonneg _) e
  rw [Finsupp.notMem_support_iff.mp e,norm_zero]
  exact sum_nonneg fun _ _ => norm_nonneg _

variable {p : ℕ} [Fact p.Prime]

abbrev incl (p : ℕ) [Fact p.Prime] := algebraMap ℤ_[p] ℚ_[p]

lemma incl_inj : Function.Injective (incl p) := fun _ _ e => Subtype.ext e

lemma scaled_rep {a : ℕ} {z : Sc ℤ_[p] X (n+1)} {c : Sc ℚ_[p] X (n+1)}
    (g : Basis Set.univ z) (f : Basis Set.univ (coeff (incl p) z))
    (q : Rep (coeff (incl p) z) c) (l : size c < (p:ℝ)^(a+1)) :
    ∃ w : Sc ℤ_[p] X (n+1), Rep ((p:ℤ_[p])^a • z) w ∧
      coeff (incl p) w = (p:ℚ_[p])^a • c := by
  let d := (p:ℚ_[p])^a • c
  have b (x : Sing X (n+1)) : ‖d x‖ ≤ 1 := by
    have e : ‖c x‖ ≤ (p:ℝ)^a := by
      have u := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (c x) (a:ℤ)).mpr
      rw [←Int.natCast_succ,zpow_natCast,zpow_natCast] at u
      exact u ((norm_size c x).trans_lt l)
    rw [show d x = (p:ℚ_[p])^a * c x from rfl,norm_mul,norm_pow,Padic.norm_p,inv_pow]
    have hp : 0 < p := (Fact.out : p.Prime).pos
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa)
  let w : Sc ℤ_[p] X (n+1) :=
    Finsupp.onFinset d.support (fun x => ⟨d x,b x⟩) (by
      intro x hx
      exact Finsupp.mem_support_iff.mpr fun e => hx (Subtype.ext e))
  have ew : coeff (incl p) w = d := by ext x; rfl
  refine ⟨w,rep_pull _ incl_inj g f _ ?_,ew⟩
  rw [ew,map_pow,map_natCast]
  exact rep_smul _ q

end CyclicBar.Geo
