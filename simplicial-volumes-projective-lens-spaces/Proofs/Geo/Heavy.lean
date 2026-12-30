module

public import Proofs.Geo.Scaled

/-! Each pattern forces a separate large coefficient in a small rational cycle. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p : ℕ} [Fact p.Prime] {a : ℕ}

lemma scaled_dvd {x : ℤ_[p]} {y : ℚ_[p]} (t : incl p x = (p:ℚ_[p])^a * y)
    (l : ‖y‖ < 1) : (p:ℤ_[p])^(a+1) ∣ x := by
  let z : ℤ_[p] := ⟨y,l.le⟩
  have e : x = (p:ℤ_[p])^a * z := by
    apply incl_inj
    rw [t,map_mul,map_pow,map_natCast]
    rfl
  rw [e,pow_succ]
  exact mul_dvd_mul_left _ ((PadicInt.norm_lt_one_iff_dvd z).mp l)

lemma heavy (hm : p^(a+1) ∣ r) (e : Fin k → Bool)
    {z w : Sc ℤ_[p] (Lens h) (2*k+2)} {c : Sc ℚ_[p] (Lens h) (2*k+2)}
    (q : Rep ((p:ℤ_[p])^a • z) w) (t : coeff (incl p) w = (p:ℚ_[p])^a • c)
    (u : ¬ (p:ℤ_[p]) ∣ pair h _ (tests e) z) :
    ∃ x ∈ c.support, 1 ≤ ‖c x‖ ∧ tests (A:=ℤ_[p]) e (read x) ≠ 0 := by
  by_contra! v
  have d : (p:ℤ_[p])^(a+1) ∣ pair h _ (tests e) w := by
    rw [pair_sum]
    apply Finset.dvd_sum
    intro x _
    by_cases b : ‖c x‖ < 1
    · exact dvd_mul_of_dvd_left (scaled_dvd (congrArg (fun g => g x) t) b) _
    have cx : x ∈ c.support := Finsupp.mem_support_iff.mpr fun e => b (by simp [e])
    rw [v x cx (not_lt.mp b),mul_zero]
    exact dvd_zero _
  have j := rep_test q e
  have l : (p:ℤ_[p])^(a+1) ∣ (↑r:ℤ_[p]) := by
    simpa only [Nat.cast_pow] using (Nat.cast_dvd_cast (α:=ℤ_[p]) hm)
  have f := dvd_sub d (dvd_trans l j)
  rw [sub_sub_cancel,map_smul,smul_eq_mul,pow_succ] at f
  have hp : 0 < p := (Fact.out : p.Prime).pos
  exact u ((mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne') : (p:ℤ_[p])^a ≠ 0)).mp f)

lemma heavy_size (hm : p^(a+1) ∣ r) {z : Sc ℤ_[p] (Lens h) (2*k+2)}
    (g : Basis Set.univ z) (f : Basis Set.univ (coeff (incl p) z))
    (u : ∀ e : Fin k → Bool, ¬ (p:ℤ_[p]) ∣ pair h _ (tests e) z)
    (c : Sc ℚ_[p] (Lens h) (2*k+2)) (q : Rep (coeff (incl p) z) c) :
    min (2^k) ((p:ℝ)^(a+1)) ≤ size c := by
  by_cases b : size c < (p:ℝ)^(a+1)
  · obtain ⟨w,d,t⟩ := scaled_rep g f q b
    choose x m l he using fun e => heavy hm e d t (u e)
    have i : Function.Injective x := fun e e' v =>
      tests_unique (A:=ℤ_[p]) _ _ _ (he e) (by rw [v];exact he e')
    refine le_trans (min_le_left _ _) ?_
    calc
      _ = ∑ _e : Fin k → Bool, (1:ℝ) := by simp
      _ ≤ ∑ e, ‖c (x e)‖ := sum_le_sum fun e _ => l e
      _ = ∑ y ∈ univ.image x, ‖c y‖ := (sum_image (f:=fun y => ‖c y‖) i.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun e _ => m e)
        fun _ _ _ => norm_nonneg _
  exact le_trans (min_le_right _ _) (not_lt.mp b)

lemma all_odd (hr : 2 ∣ r) (d : pair (allowed_odd k r) (2*k+1) (oddTest k) (oddClass r k) = 1)
    (e : Fin k → Bool) : ¬ (↑(2:ℕ):ℤ_[2]) ∣ pair (allowed_odd k r) _ (tests e) (oddClass r k) := by
  let φ := red.comp residue4
  let z := oddClass (A:=F) r k
  have t := tests_two hr e (words z) (words_uniform z)
    (words_cycle (odd_basis r k).2.1)
  rw [words_eval,words_eval,d] at t
  have f : φ (pair (allowed_odd k r) _ (tests e) (oddClass r k)) = 1 := by
    rw [←t,show z = coeff φ (oddClass r k) from (coeff_oddClass _ _ _).symm,pair_sum,pair_coeff]
    simp only [map_sum,map_mul,tests_map]
  rintro ⟨b,hb⟩
  rw [hb,map_mul,map_natCast,show (↑(2:ℕ) : F) = 0 by decide,zero_mul] at f
  exact zero_ne_one f

end CyclicBar.Geo
