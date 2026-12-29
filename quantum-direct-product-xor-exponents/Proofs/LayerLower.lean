module

public import Proofs.CenterEnergy
public import Proofs.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Discounted rotation realized by averaging the responses on the split pairs. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S : Finset (Fin n)} {g : Vec (Label n h)} {P : MetricForm (Label n h)}


theorem sum_query (hg : balances b S g) (hb : 0 < b) (hs : #S=b+2*j)
    (hP : ∀ i v, z^2 * P (ray (oracle i v)) ≤ P (ray v)) (t : ℝ) :
    let d (i : Fin n) := offset (ratio b j) i g
    z^2 * (#S * ((ratio b j+z*t)^2 * P (ray (flip g))) + ∑ i ∈ S, P (ray (flip (d i)))) ≤
      #S * ((1+ratio b j*z*t)^2 * P (ray g)) + (z*t)^2 * ∑ i ∈ S, P (ray (d i)) := by
  intro d
  let u := ratio b j
  have he (i) : oracle i ((1+u*z*t) • g + (z*t) • d i) =
      (u+z*t) • flip g + (1:ℝ) • flip (d i) := by
    have hu : (1+u*z*t) • g + (z*t) • d i = g + (z*t) • op i g := by
      unfold d offset u
      ext;simp;ring
    rw [hu,oracle,LinearMap.comp_apply,map_add,map_smul,op_twice]
    unfold d offset u
    rw [map_add,map_smul,map_sub,map_smul]
    ext;simp;ring
  have hw := sum_le_sum (s:=S) fun i _ => hP i ((1+u*z*t) • g + (z*t) • d i)
  have hc : ∑ i ∈ S, d i = 0 := hg.center hb hs
  have hfc : ∑ i ∈ S, flip (d i) = 0 := by rw [← map_sum,hc,map_zero]
  simp only [he,←mul_sum] at hw
  rw [center_scaled P hfc,center_scaled P hc,one_pow,one_mul] at hw
  exact hw

theorem lower_metric (hg : balances b S g) (hb : 0 < b) (hs : #S=b+2*j)
    (hP : ∀ i v, z^2 * P (ray (oracle i v)) ≤ P (ray v)) (hz : 0 < z) (hz' : z ≤ 1) :
    (responseAt b z j)^2 * P (ray (flip g)) ≤ P (ray g) := by
  induction j generalizing S g with
  | zero =>
    have hs' : #S=b := by omega
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #S)
    simpa only [responseAt,oracle,LinearMap.comp_apply,hg.end_sign hs' hi] using hP i g
  | succ j ih =>
    let u := ratio b (j+1)
    let t := responseAt b z j
    let d (i : Fin n) := offset u i g
    have hd : ∑ i ∈ S, d i = 0 := hg.center hb hs
    have hfd : ∑ i ∈ S, flip (d i) = 0 := by rw [← map_sum,hd,map_zero]
    have hm (i) (hi : i ∈ S) (l) (hl : l ∈ S) :
        t^2 * P (ray (d i-d l)) ≤ P (ray (flip (d i)-flip (d l))) := by
      by_cases h : i=l
      · simp [h]
      have he : d i-d l = op i g-op l g := by simp [d,offset]
      rw [←map_sub,he]
      have hc : #((S.erase i).erase l) = b+2*j := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,hl⟩),card_erase_of_mem hi];omega
      simpa only [twice] using ih (hg.erase hi hl h).negate hc
    have ht := sum_le_sum (s:=S) fun i hi => sum_le_sum (s:=S) fun l hl => hm i hi l hl
    simp only [← mul_sum] at ht
    rw [center_diff P hd,center_diff P hfd,mul_left_comm] at ht
    have hS : 0 < (#S:ℝ) := by exact_mod_cast (show 0 < #S by omega)
    have hu := le_of_mul_le_mul_left ht (by positivity)
    have hw := sum_query hg hb hs hP t
    change z^2*(#S*((u+z*t)^2*P (ray (flip g)))+∑ i ∈ S, P (ray (flip (d i)))) ≤
      #S*((1+u*z*t)^2*P (ray g))+(z*t)^2*∑ i ∈ S, P (ray (d i)) at hw
    have h₁ : 0 < u := ratio_pos hb
    have h₂ : 0 < t := (response_bounds hb hz hz').1
    change (step z u t)^2 * P (ray (flip g)) ≤ _
    rw [step,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hS
    linarith only [hw,mul_le_mul_of_nonneg_left hu (sq_nonneg z)]

theorem lower_price [Nonempty (Label n h)] (hn : b+2*h=n) (hb : 0 < b)
    (hz : 0 < z) (hz' : z ≤ 1)
    (hp : cohValid code (signed (uniformLaw _) target) z P) :
    (responseAt b z h)^2 ≤ P 1 := by
  have he : dot (signed (uniformLaw _) target) (flip (1:Vec (Label n h))) = 1 := by
    simp only [dot,signed,uniformLaw,flip,diag_apply,Pi.one_apply,mul_one,mul_assoc,target_sq,
      sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have ht := hp.1 (flip 1)
  rw [he,one_pow] at ht
  have hh := lower_metric (P:=P) (balanced_all hn 1) hb (by rw [card_univ,Fintype.card_fin,hn])
    (fun i v => by rw [← switch]; exact hp.2 i v) hz hz'
  rw [show ray (1:Vec (Label n h))=1 by ext;simp [ray]] at hh
  exact le_trans (le_mul_of_one_le_right (sq_nonneg _) ht) hh

end DirectProduct.Layers
