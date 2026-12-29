module

public import Proofs.Shift

@[expose] public section

namespace DenseSpectrum

open SemidirectProduct

abbrev Z := Multiplicative ℤ
abbrev Base := Shift Z Z

def T : Z := Multiplicative.ofAdd 1

def lamp : Base := inl (FreeGroup.of (1:Z))
def step : Base := inr T

theorem generate_base : Subgroup.closure ({lamp,step} : Set Base) = ⊤ := by
  let t : Z := Multiplicative.ofAdd 1
  let S : Set Base := {inl (FreeGroup.of (1:Z)), inr t}
  let H := Subgroup.closure S
  have ht (x : Z) : (inr x : Base) ∈ H := by
    have h : (inr t : Base) ∈ H := Subgroup.subset_closure (by simp [S])
    have e : t ^ x.toAdd = x := by
      apply Multiplicative.toAdd.injective
      simp [t]
    rw [← e,map_zpow]
    exact H.zpow_mem h _
  have hx (x : Z) : (inl (FreeGroup.of x) : Base) ∈ H := by
    have h : (inl (FreeGroup.of (1:Z)) : Base) ∈ H := Subgroup.subset_closure (by simp [S])
    have hh := H.mul_mem (H.mul_mem (ht x) h) (ht x⁻¹)
    have he : (inr x * inl (FreeGroup.of (1:Z)) * inr x⁻¹ : Base) = inl (FreeGroup.of x) := by
      apply SemidirectProduct.ext
      · rw [mult_left,mult_left]
        simp [smul_eq_mul]
      · simp
    rwa [he] at hh
  apply top_unique
  intro g _
  have ha (a : FreeGroup Z) : (inl a : Base) ∈ H := by
    induction a using FreeGroup.induction_on with
    | one => rw [map_one];exact H.one_mem
    | of x => exact hx x
    | inv_of x h => rw [map_inv];exact H.inv_mem h
    | mul x y h₁ h₂ => rw [map_mul];exact H.mul_mem h₁ h₂
  rw [← inl_left_mul_inr_right g]
  exact H.mul_mem (ha _) (ht _)

theorem fg_base : Group.FG Base :=
  Group.fg_iff.mpr ⟨_,generate_base,by simp⟩

structure Profile where
  seq : ℕ → ℝ
  zero : seq 0 = 0
  lo : ∀ i, 0 ≤ seq i
  hi : ∀ i, seq i ≤ 1

variable (v : Profile)

noncomputable def kernel (x y : Z) :=
  v.seq ((x.toAdd-y.toAdd).toNat/2) - v.seq ((y.toAdd-x.toAdd).toNat/2)

theorem skew (x y : Z) : kernel v y x = -kernel v x y := by unfold kernel;ring

theorem kernel_bound (x y : Z) : |kernel v x y| ≤ 1 := by
  let i := (x.toAdd-y.toAdd).toNat/2
  let j := (y.toAdd-x.toAdd).toNat/2
  change |v.seq i - v.seq j| ≤ 1
  exact abs_le.mpr ⟨by linarith [v.lo i,v.hi j],by linarith [v.lo j,v.hi i]⟩

noncomputable def defect (x : Base) := score (kernel v) x.left

theorem bounded_defect (x y : Base) : |defect v (x*y) - defect v x - defect v y| ≤ 3 := by
  have hh : score (kernel v) (act x.right y.left) = score (kernel v) y.left := by
    rw [score_action]
    have he : (fun a b => kernel v (x.right • a) (x.right • b)) = kernel v := by
      funext a b
      simp [kernel,smul_eq_mul]
    rw [he]
  have h := score_bound (skew v) zero_le_one (kernel_bound v) x.left (act x.right y.left)
  rwa [hh,mul_one] at h

def mirrors (x y : Z) : Prop := x = y ∨ x = y⁻¹

theorem mirrors_symm {x y : Z} : mirrors x y → mirrors y x := by
  rintro (rfl|rfl);exact .inl rfl;exact .inr (inv_inv _).symm

theorem mirrors_trans : ∀ {x y z : Z}, mirrors x y → mirrors y z → mirrors x z := by
    rintro x y z (rfl|rfl) (rfl|rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl (inv_inv _)

def reflected := allowed mirrors mirrors_symm mirrors_trans

noncomputable def potential (x : Z) := kernel v x x⁻¹ / 2

theorem mirror_diff (x y : Z) (h : mirrors x y) : kernel v x y = potential v x - potential v y := by
  rcases h with rfl|rfl
  · linarith [skew v x x]
  · unfold potential
    rw [inv_inv, skew v y y⁻¹]; ring

theorem mirror_eval {g : FreeGroup Z} (h : g ∈ reflected) :
    score (kernel v) g = value (potential v) g := by
  have hh := weight_change (fun _ _ => 0) (kernel v) (potential v)
    (fun x y h => (sub_zero _).trans (mirror_diff v x y h)) (show Pairs mirrors g.toWord from h)
  have he (u : Letters Z) : weight (fun _ _ => 0) u = 0 := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      cases u with
      | nil => rfl
      | cons b u => simp [weight,contribution] at *;exact ih
  rwa [FreeGroup.mk_toWord, he,sub_zero] at hh

def edge : Subgroup Base := reflected.map inl

theorem edge_hom (a b : Base) (ha : a ∈ edge) (hb : b ∈ edge) :
    defect v (a*b) = defect v a + defect v b := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  rw [← map_mul]
  change score (kernel v) (x*y) = score (kernel v) x + score (kernel v) y
  rw [mirror_eval v (reflected.mul_mem hx hy), mirror_eval v hx, mirror_eval v hy,value_mul]

def marker (n : ℕ) : Base := inl (pair (Multiplicative.ofAdd (n:ℤ)) (Multiplicative.ofAdd (n:ℤ))⁻¹)

theorem marker_mem (n : ℕ) : marker n ∈ edge :=
  ⟨_, pair_mem (R := mirrors) mirrors_symm mirrors_trans (.inr (inv_inv _).symm),rfl⟩

theorem marker_value (n : ℕ) : defect v (marker n) = v.seq n := by
  let x : Z := Multiplicative.ofAdd (n:ℤ)
  change score (kernel v) (pair x x⁻¹) = _
  rw [score_pair (skew v)]
  change v.seq (((n:ℤ) - -(n:ℤ)).toNat/2) - v.seq ((-(n:ℤ) - (n:ℤ)).toNat/2) = _
  rw [show ((n:ℤ) - -(n:ℤ)).toNat/2 = n by omega,
      show (-(n:ℤ) - (n:ℤ)).toNat/2 = 0 by omega,v.zero,sub_zero]

end DenseSpectrum
