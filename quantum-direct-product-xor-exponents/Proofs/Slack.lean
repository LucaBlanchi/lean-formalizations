module

public import Proofs.SubsetWeights
public import Proofs.Subwords
public import Proofs.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scheduling a fixed cheap subset when the optimal delay lies strictly
between consecutive integers. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F d p : Vec X} {q n m L : ℕ}
    {D H δ : ℝ}

theorem reserve (hH : 1 ≤ H) (hδ : 0 < δ) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ n in atTop,∃ (s : Finset (Fin n)) (L : ℕ),
      (s.card:ℝ) ≤ B*third n ∧ H*third n ≤ L ∧ 3*(L:ℝ) ≤ δ*s.card := by
  let K := 3*(H+1)/δ
  have hk : 0 < K := div_pos (by linarith) hδ
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [third_slack (by norm_num : (0:ℝ)<1) (K+1),eventually_gt_atTop 0] with n he hn
  simp only [zero_mul,zero_add,one_mul] at he
  have ht := third_ge hn
  let l := ⌈K*third n⌉₊
  let L := ⌈H*third n⌉₊
  have h₁ : (l:ℝ) ≤ (K+1)*third n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K*third n from mul_nonneg hk.le (by linarith))
    unfold l;linarith
  have h₂ : (L:ℝ) ≤ (H+1)*third n := by
    have := Nat.ceil_lt_add_one (show 0 ≤ H*third n from mul_nonneg (by linarith) (by linarith))
    unfold L;linarith
  have hu : l ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin];exact_mod_cast (h₁.trans he)
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq hu
  refine ⟨s,L,?_,Nat.le_ceil _,?_⟩
  · rwa [hs]
  rw [hs]
  have h₃ : δ*(K*third n) ≤ δ*l := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hδ.le
  rw [←mul_assoc,show δ*K=3*(H+1) by unfold K;field_simp] at h₃
  linarith

theorem uniform_margin (hp : ∀ x,0 < F x*p x) :
    ∃ c : ℝ,0 < c ∧ ∀ x,Real.exp (-c) ≤ F x*p x := by
  let u x := |Real.log (F x*p x)|
  refine ⟨1+∑ x,u x,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _),fun x => ?_⟩
  have hh : u x ≤ ∑ y,u y := single_le_sum (f:=u) (fun _ _ => abs_nonneg _) (mem_univ _)
  exact (Real.exp_le_exp.mpr (by unfold u at *;linarith [neg_le_abs (Real.log (F x*p x))] :
    -(1+∑ x,u x) ≤ Real.log (F x*p x))).trans (Real.exp_log (hp _)).le

omit [Fintype X] in
theorem margin_prod (hp : ∀ x,Real.exp (-H) ≤ F x*p x) (s : Finset (Fin n)) (w : Word X n) :
    Real.exp (-H*s.card) ≤ ∏ i ∈ s,F (w i)*p (w i) := by
  have he : Real.exp (-H*s.card) = ∏ _ ∈ s,Real.exp (-H) := by
    rw [prod_const,mul_comm,Real.exp_nat_mul]
  rw [he]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun _ _ => hp _)

namespace Timed
variable (C : Timed enc F d)

include C in
theorem several (hf : ∀ x,F x*F x=1) (hD : 0 ≤ D) (hd : ∀ x,0 ≤ d x)
    (hb : ∀ x,d x ≤ D) (hq : 0 < q) (hq' : D ≤ q) :
    ∃ H : ℝ,1 ≤ H ∧ ∀ n m L : ℕ,0 < n → m ≤ n → H*third n ≤ L →
      ∃ (t : ℕ), (t:ℝ) ≤ D*m + 3*L ∧ ∃ R : ℝ,∃ f,0 < R ∧ R ≤ (t:ℝ)+1 ∧
        Transition enc m t f ∧ ∀ w,1/2 ≤ (∏ i,F (w i)) * f w * R := by
  let P := ∑ x,C.price q x
  have hp : 0 ≤ P := sum_nonneg fun _ _ => C.price_nonneg _ _
  let H := 2*P+2*D+2
  have hh : 1 ≤ H := by unfold H;linarith
  refine ⟨H,hh,fun n m L hn hm he => ?_⟩
  have h₁ := third_ge hn
  have h₂ : H ≤ L := (le_mul_of_one_le_right (by linarith) h₁).trans he
  have hl : 0 < L := by exact_mod_cast (show (0:ℝ) < L by linarith)
  let t := ⌊D*m⌋₊+3*L
  have ht (w : Word X m) : (∑ i,d (w i)) + 3*L ≤ ((t+1:ℕ):ℝ) := by
    have hs := sum_le_sum (s:=univ) (fun i _ => hb (w i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    unfold t;push_cast;linarith [Nat.lt_floor_add_one (D*m)]
  obtain ⟨R,f,hR,hR',hu,hf'⟩ := C.ramp_protocol hf hl hd
    (fun x => by unfold H at h₂;linarith [hb x]) hq (fun x => (hb x).trans hq')
    (by unfold t;omega : 3*L ≤ t+1) ht
  refine ⟨t,?_,R,f,hR,by simpa using hR',hu,fun w => le_trans ?_ (hf' w)⟩
  · unfold t;push_cast;linarith [Nat.floor_le (show 0 ≤ D*m by positivity)]
  have hs : (∑ i,C.price q (w i)) ≤ n*P := by
    refine le_trans (sum_le_sum (s:=univ) (fun i _ => show C.price q (w i) ≤ P from
      single_le_sum (f:=C.price q) (fun _ _ => C.price_nonneg _ _) (mem_univ _))) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hp
  have h₃ : 2*P ≤ H^3 := (by unfold H;linarith : 2*P ≤ H).trans (le_self_pow₀ hh (by decide : 3 ≠ 0))
  have h₄ := pow_le_pow_left₀ (show 0 ≤ H*third n from mul_nonneg (by linarith) (by linarith)) he 3
  rw [mul_pow,third_cube] at h₄
  have hr : (∑ i,C.price q (w i))/(L:ℝ)^3 ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) n)]
  linarith

end Timed
end DirectProduct.Clock
