module
public import Proofs.OrdinaryGain
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

/-- The gap at the first switched word suffices. A deliberately smaller
power avoids estimates at the precise cutoff. -/
theorem full_cost (n : ℕ) (hn : 100*log d ≤ (levels n).N) (hd : 100000000 ≤ d)
    {w t : ℝ} (hw : w ∈ Window d) (ht : t ∈ Domain d)
    (he : t * green (coeff n) fullBits t = w) :
    w⁻¹ + 6*rho w + w^(2*digits n+3) ≤ t⁻¹ := by
  obtain ⟨u,hu,hu'⟩ := ordinary_inverse n hn hd blank hw
  obtain ⟨tp,tu,wp,wu⟩ := ordinary_domain hd hw ht
  obtain ⟨up,uu,_⟩ := ordinary_domain hd hw hu
  have hh := coeff_walks n hn
  have lo : w ≤ 2*t := by
    have := (hh.bounds fullBits (show t ∈ Icc (0:ℝ) (1/1000) from ⟨tp.le,tu⟩)).2
    nlinarith
  have hg := mul_le_mul_of_nonneg_left (coeff_gain n ⟨tp.le,tu⟩) tp.le
  have ut : t ≤ u := by
    by_contra! h
    have hi := hh.increasing blank (l := 0) (u := 1/1000) le_rfl le_rfl
      (show (⟨u,up.le,uu⟩ : Icc (0:ℝ) (1/1000)) < ⟨t,tp.le,tu⟩ from h)
    change u * green (coeff n) blank u < t * green (coeff n) blank t at hi
    linarith [mul_pos tp (pow_pos tp (digits n))]
  have hl := green_lip hh blank tp.le ut uu
  have low : w^(2*digits n+3) ≤ u-t := by
    rw [pow_add,pow_mul]
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg w) (show w^2 ≤ t by nlinarith) (digits n))
      (pow_nonneg wp.le 3)
    have h2 : w^3 ≤ t/2 := by nlinarith [mul_le_mul_of_nonneg_left wu (sq_nonneg w)]
    linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg tp.le (digits n))]
  rw [← empty_cost n hd hw hu hu',add_comm,← le_sub_iff_add_le,inv_sub_inv' tp.ne' up.ne']
  rw [show t⁻¹ * (u-t) * u⁻¹ = (u-t)/(t*u) by ring]
  exact low.trans (le_div_iff₀ (mul_pos tp up) |>.mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr ut) (by nlinarith)))

theorem ordinary_bundle (n : ℕ) (hn : 100*log d ≤ (levels n).N) (hd : 100000000 ≤ d)
    (hb : 6 ≤ b) (x : Bits) :
    ∃ a : ℝ → ℝ, Bundle d b 6 a ∧ ∀ w ∈ Window d, ∃ t ∈ Domain d,
      t * green (coeff n) x t = w ∧ a w = t⁻¹ - w⁻¹ := by
  choose! t ht he using fun w (hw : w ∈ Window d) => ordinary_inverse n hn hd x hw
  let Q : Block d b := {
    G := sixGroup ((levels n).selection x)
    I := Face
    rf := six_rf n x
    S := sixMark ((levels n).selection x)
    marks := (six_mark _).sym
    bound := by simpa [Face,Color] using hb
    cost := fun w => (t w)⁻¹ - w⁻¹
    responds := fun w hw => ordinary_response n hd x hw (ht _ hw) (he _ hw)
  }
  exact ⟨Q.cost,(show Q.deg = 6 by simp [Q,Block.deg,Face,Color]) ▸ Bundle.single Q,
    fun w hw => ⟨t w,ht w hw,he w hw,rfl⟩⟩

theorem ordinary_interval {k : ℕ} (n : ℕ) (hn : 100*log k ≤ (levels n).N)
    (hd : 100000000 ≤ (k:ℝ)) (hb : 6 ≤ b) (hs : 20*b ≤ √k)
    {l : ℕ} (hk : l + 6 = k) {A : ℝ → ℝ} (h : Bundle k b l A)
    (hc : ContinuousOn A (Window k)) {x : ℝ} (hx : x ≤ 4 * √k)
    (low : ∃ w ∈ Window k, w⁻¹ + A w + 6*rho w ≤ x)
    (high : ∀ w ∈ Window k, x ≤ w⁻¹ + A w + 6*rho w + w^(2*digits n+3)) :
    symDegree k (x / k) := by
  obtain ⟨v,hv,hr,_⟩ := explicit_interval false (levels n) hd hn (by norm_num : (0:ℝ) < 1) hc
  have mem : x ∈ range v := by
    rw [hr]
    constructor
    · obtain ⟨w,hw,hl⟩ := low
      obtain ⟨t,ht,he⟩ := ordinary_inverse n hn hd blank hw
      refine ((hv blank).2 ⟨w,hw,t,ht,he,rfl⟩).trans ?_
      rw [one_div,empty_cost n hd hw ht he]
      linarith
    · obtain ⟨w,hw,t,ht,he,eq⟩ := (hv fullBits).1
      rw [eq,one_div]
      linarith [high w hw,full_cost n hn hd hw ht he]
  obtain ⟨u,rfl⟩ := mem
  obtain ⟨a,ha,ha'⟩ := ordinary_bundle n hn hd hb u
  have hh := h.add ha
  rw [hk] at hh
  apply hh.realize (by linarith) hs hx
  · intro w hw
    obtain ⟨t,ht,he,eq⟩ := ha' w hw
    have hh := (hv u).2 (show A w + 1/t ∈ _ from ⟨w,hw,t,ht,he,rfl⟩)
    rw [eq]
    rw [one_div] at hh
    linarith
  obtain ⟨w,hw,t,ht,he,eq⟩ := (hv u).1
  obtain ⟨s,hs',hs'',he'⟩ := ha' w hw
  have hh := (coeff_walks n hn).increasing u (l := 1/(8*√k)) (u := 10/√k)
    (by positivity) (window_small hd ⟨hw.1.trans hw.2,le_rfl⟩)
  have st : s = t := congrArg Subtype.val
    (hh.injective (a₁ := ⟨s,hs'⟩) (a₂ := ⟨t,ht⟩) (hs''.trans he.symm))
  refine ⟨w,hw,?_⟩
  rw [he',st,eq,one_div]
  linarith

end
end SpectralRadii.Walk
