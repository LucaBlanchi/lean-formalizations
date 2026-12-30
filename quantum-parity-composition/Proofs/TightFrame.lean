module

public import Proofs.RankOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two trace identities for the unselected vectors. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Barrier
open Finset
open scoped Classical
variable {W I : Type} [Fintype W] [Fintype I] {G : Op W}

structure Tight (u : I → Vec W) : Prop where
  full : ∀ v,∑ i,inner (u i) v • u i = v
  equal : ∀ i,Fintype.card I * inner (u i) (u i) = (Fintype.card W:ℝ)

def gap (u : I → Vec W) (S : Finset I) (b : ℝ) : Op W :=
  b • LinearMap.id - ∑ i ∈ S,beam (u i)

variable {u : I → Vec W} {S : Finset I} {b : ℝ}

omit [Fintype I] in
theorem gap_adj (u : I → Vec W) (S : Finset I) (b : ℝ) (v w : Vec W) :
    inner (gap u S b v) w = inner v (gap u S b w) := by
  simp only [gap,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.id_apply,
    sub_left,sub_right,scale_left,scale_right,sum_left,sum_right,beam_adj]

theorem Tight.gap_trace [Nonempty I] (h : Tight u) (S : Finset I) (b : ℝ) :
    tr (gap u S b) = (Fintype.card W:ℝ) * (b-#S/(Fintype.card I:ℝ)) := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have e (i) : tr (beam (u i)) = (Fintype.card W:ℝ)/Fintype.card I := by
    rw [beam_trace,eq_div_iff hn.ne',mul_comm,h.equal]
  change ∑ j,inner (gap u S b (basis j)) (basis j) = _
  simp only [gap,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,sub_left,scale_left,basis_norm,sum_left,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [sum_comm]
  change _ - (∑ i ∈ S,tr (beam (u i))) = _
  rw [sum_congr rfl (fun i _ => e i),sum_const,nsmul_eq_mul]
  ring

theorem Tight.rest (h : Tight u) (S : Finset I) (b : ℝ) (v : Vec W) :
    ∑ i ∈ Sᶜ,beam (u i) v = (1-b) • v + gap u S b v := by
  have e : ∑ i,beam (u i) v = v := h.full v
  rw [←sum_add_sum_compl S] at e
  simp only [gap,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply,sub_smul,one_smul]
  rw [←sub_eq_iff_eq_add'.mpr e.symm]
  abel

theorem Tight.rem_trace (h : Tight u) (S : Finset I) (b : ℝ) (L : Op W) :
    ∑ i ∈ Sᶜ,inner (L (u i)) (u i) =
      (1-b)*tr L + ∑ j,inner (L (gap u S b (basis j))) (basis j) := by
  have e (i) : inner (L (u i)) (u i) =
      ∑ j,inner (L (beam (u i) (basis j))) (basis j) := by
    simp only [beam_apply,map_smul,basis_right];unfold inner;exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [e]
  rw [sum_comm,tr,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_left,←map_sum,h.rest S b,map_add,map_smul,add_left,scale_left]

theorem Tight.first (h : Tight u) (k : Inverse (gap u S b) G) :
    ∑ i ∈ Sᶜ,inner (G (u i)) (u i) = (1-b)*tr G + Fintype.card W := by
  rw [h.rem_trace S b]
  simp [k.left,basis]

theorem Tight.second [Nonempty I] (h : Tight u) (k : Inverse (gap u S b) G)
    (hb : (#S:ℝ)/Fintype.card I < b) :
    ∑ i ∈ Sᶜ,inner (G (u i)) (G (u i)) ≤ (1-(#S:ℝ)/Fintype.card I)*size G := by
  have he := h.rem_trace S b (G.comp G)
  have e : tr (G.comp G) = size G := by
    simp only [tr,size,LinearMap.comp_apply,k.symmetric (G _)]
  rw [e] at he
  simp only [LinearMap.comp_apply,k.left,k.symmetric (G _)] at he
  have hh := k.ratio (sub_pos.mpr hb) (h.gap_trace _ _)
  rw [he]
  change (1-b)*size G + tr G ≤ _
  linarith

end ParityComposition.Barrier
