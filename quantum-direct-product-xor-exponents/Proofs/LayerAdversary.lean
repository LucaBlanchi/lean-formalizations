module
public import Proofs.Numerals

public import Proofs.LayerEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Additive adversary duality on centered complementary layers. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n}


attribute [local instance] DirectProduct.twoAtLeastTwo in
def admissible {X A : Type} [Fintype X] (enc : X → Cube A) (F : Vec X) (H : End X) :=
  self H ∧ (∀ v,H (diag F v) = -diag F (H v)) ∧
  ∀ i v, dot (H v) v - dot (H (toggle enc i v)) (toggle enc i v) ≤ 2*dot v v

def signedAdv {X A : Type} [Fintype X] (enc : X → Cube A) (F : Vec X) :=
  sSup {a : ℝ | ∃ H, admissible enc F H ∧ ∃ v, 0 < dot v v ∧ a * dot v v = dot (H v) v}

def evalForm {X : Type} [Fintype X] (D : End X) : MetricForm X where
  toFun H := ∑ x, D (H x) x
  map_add' := by intros;simp [Finset.sum_add_distrib]
  map_smul' := by intros;simp [←Finset.mul_sum]

theorem evalRay {X : Type} [Fintype X] (D : End X) (v : Vec X) :
    evalForm D (ray v) = dot (D v) v := by
  change ∑ x, D (v x • v) x = _
  simp [dot,mul_comm]

theorem normRay {X : Type} [Fintype X] (v : Vec X) :
    evalForm LinearMap.id (ray v) = dot v v := evalRay _ _

theorem flip_energy (ha : admissible code target B) (v : Vec (Label n h)) :
    evalForm B (ray (flip v)) = -evalForm B (ray v) := by
  have hn (u w : Vec (Label n h)) : dot (-u) w = -dot u w := by simp [dot,sum_neg_distrib]
  rw [evalRay,evalRay,ha.2.1,hn,flip_dot,twice]

theorem color_energy (ha : admissible code target B) (v : Vec (Label n h)) (he : op i v = v) :
    evalForm B (ray v) ≤ evalForm LinearMap.id (ray v) := by
  have ht := ha.2.2 i v
  rw [switch,oracle,LinearMap.comp_apply,he,←evalRay,←evalRay,flip_energy ha] at ht
  rw [normRay]
  linarith

theorem summed_norm {u : ℝ} (hd : ∑ i ∈ S, offset u i g = 0) :
    ∑ i ∈ S, evalForm LinearMap.id (ray (offset u i g)) =
      #S * (1-u^2) * evalForm LinearMap.id (ray g) := by
  have ha := center_sum (evalForm LinearMap.id) hd (u • g)
  have he (i : Fin n) : u • g + offset u i g = op i g := by rw [offset,add_sub_cancel]
  have hn (i : Fin n) : dot (op i g) (op i g) = dot g g := by
    unfold dot;apply sum_congr rfl;intro x _
    simp only [op,diag_apply,mul_mul_mul_comm (tone i x) (g x) _ _,tone_sq,one_mul]
  simp only [he,scale,normRay,hn,sum_const,nsmul_eq_mul] at ha
  simp only [normRay]
  linarith

theorem checked (ha : admissible code target B) (hg : balances b S g)
    (hb : 0 < b) (hs : #S=b+2*j) :
    evalForm B (ray g) ≤ exponent b j * evalForm LinearMap.id (ray g) := by
  induction j generalizing S g with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #S)
    rw [show exponent b 0 = 1 by simp [exponent];positivity,one_mul]
    exact color_energy ha g (hg.end_sign (by omega) hi)
  | succ j ih =>
    let u := ratio b (j+1)
    let d (i : Fin n) := offset u i g
    have hd : ∑ i ∈ S, d i = 0 := hg.center hb hs
    have he (i : Fin n) (hi : i ∈ S) (l : Fin n) (hl : l ∈ S) :
        -evalForm B (ray (d i-d l)) ≤ exponent b j * evalForm LinearMap.id (ray (d i-d l)) := by
      by_cases h : i=l
      · simp [h]
      have hc : #((S.erase i).erase l) = b+2*j := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,hl⟩),card_erase_of_mem hi];omega
      rw [show d i-d l = op i g-op l g by simp [d,offset]]
      have ht := ih (hg.erase hi hl h).negate hc
      rw [flip_energy ha,normRay,flip_dot,twice,←normRay] at ht
      exact ht
    have hh := sum_le_sum (s:=S) fun i hi => sum_le_sum (s:=S) fun l hl => he i hi l hl
    simp only [sum_neg_distrib,←mul_sum] at hh
    rw [center_diff _ hd,center_diff _ hd,summed_norm hd] at hh
    have hS : 0 < (#S:ℝ) := by exact_mod_cast (show 0 < #S by omega)
    have hu : 0 < u := ratio_pos hb
    have h' (i : Fin n) : op i ((1+u) • g + d i) = (1+u) • g + d i := by
      rw [show (1+u) • g + d i = g + op i g by unfold d;rw [add_smul,one_smul,add_assoc,offset,add_sub_cancel],
        map_add,op_twice,add_comm]
    have ht := sum_le_sum (s:=S) fun i _ => color_energy ha _ (h' i)
    rw [center_sum _ hd,center_sum _ hd,scale,scale _ (1+u),summed_norm hd] at ht
    rw [exponent_step hb]
    change _ ≤ (1+slopeFactor u * (1+exponent b j)) * _
    unfold slopeFactor
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*#S*#S*(1+u)^2 by positivity)
    have eq (a : ℝ) : 2*#S*#S*(1+u)^2 * ((1+(1-u)/(1+u)*(1+exponent b j))*a) =
        2*#S*#S*((1+u)^2+(1-u^2)*(1+exponent b j))*a := by field_simp;ring
    rw [eq]
    linarith only [hh,mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2*#S by positivity)]

end DirectProduct.Layers
