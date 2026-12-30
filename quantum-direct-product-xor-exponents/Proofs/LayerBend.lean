module

public import Proofs.Bend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first two harmonic levels certify strict curvature. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset Bend
open scoped Classical
variable {n h b : ℕ}

theorem layer_bend (hn : b+2*h=n) (hb : 0 < b) (hh : 0 < h) :
    Nonempty (Bend.Witness (code (n:=n) (h:=h)) target (exponent b h)) := by
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨H,hs,_,hd⟩ := weighted (weight_coherent (n:=n) (h:=h+1) (b:=b))
    let D := exponent b (h+1)
    let r := exponent b h
    let u := ratio b (h+1)
    let l := u*(D+r)
    have hu : 0 < u := ratio_pos hb
    have hu' : u < 1 := ratio_lt hb
    have hD : 0 < D := by unfold D exponent;positivity
    have hr : 0 < r := by unfold r exponent;positivity
    have hl : 0 < l := by unfold l;positivity
    have h₁ : l = 2-D+r := by
      unfold l D r u ratio exponent;push_cast;field_simp;ring
    have h₂ : 0 < D+r-l := by
      unfold l;exact sub_pos.mpr (mul_lt_of_lt_one_left (by positivity) hu')
    have ha := additive_witness hn hb hs hd
    have he : H 1 = D • (1:Vec (Label n (h+1))) := hd _ _ (.low Face.start)
    refine ⟨⟨H,l*(D+r-l),r,mul_pos hl h₂,hD,target_sq,ha,he,fun i => ?_⟩⟩
    let E := LinearMap.ker (H - r • LinearMap.id)
    have ee (v) : v ∈ E ↔ H v = r • v := by simp [E,sub_eq_zero]
    have hmem : flip (offset u i (1:Vec (Label n (h+1)))) ∈ E :=
      Face.start.raise hn hb (mem_univ _) E fun _ _ h => (ee _).mpr (hd _ _ (.low h))
    have ht := (ee _).mp hmem
    unfold offset at ht
    rw [map_sub,map_smul,map_sub,map_smul,ha.2.1 1,he,map_smul] at ht
    let w : Vec (Label n (h+1)) := op i 1
    have hv : H (flip w) = r • flip w - l • flip 1 := by
      unfold w l
      ext x
      have hh := congrFun ht x
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply] at hh ⊢
      linarith
    have hw : H w = (-r) • w + l • (1:Vec (Label n (h+1))) := by
      have eq := congrArg flip hv
      rw [ha.2.1,map_neg,twice,map_sub,map_smul,map_smul,twice,twice] at eq
      rw [←neg_inj,eq];ext x;simp;ring
    have h₃ : slack H code i 1 = l • ((1:Vec (Label n (h+1)))-w) := by
      rw [slack_eq,he]
      change _ + toggle code i (H (toggle code i 1)) = _
      rw [switch,switch]
      change _ + oracle i (H (flip w)) = _
      rw [hv,map_sub,map_smul,map_smul]
      have h₄ : oracle i (flip w) = (1:Vec (Label n (h+1))) := by
        simp [w,oracle,commute]
      have h₅ : oracle i (flip 1) = w := by simp [oracle,commute,w]
      rw [h₄,h₅]
      ext x;simp [h₁];ring
    rw [h₃,map_smul,map_sub,he,hw]
    ext x;simp;ring

end DirectProduct.Layers
