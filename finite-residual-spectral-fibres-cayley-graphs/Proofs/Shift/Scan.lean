module
public import Proofs.Shift.Bracket

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def scan (f : Colour) (t : Plane) := weigh (fun v => sign f (t+v))
lemma scan_atom (f : Colour) (t v : Plane) : scan f t (atom v) = sign f (t+v) :=
  weigh_atom _ _

variable (f : Colour) {x y : P}
theorem scan_exists (hx : x ∈ D₁) (hy : y ∈ D₁) :
    ∃ c : Record, ∀ t : P, count f ⁅x,cj t y⁆ = scan f (index t) c := by
  refine genD (R:=fun w => ∃ c : Record, ∀ t : P, count f ⁅w,cj t y⁆ = scan f (index t) c)
    hx (fun v => ?_) ⟨0,fun t => by simp [commutatorElement_def,count_one]⟩ ?_ ?_
  · refine genD (R:=fun w => ∃ c : Record, ∀ t : P, count f ⁅cj v a,cj t w⁆ = scan f (index t) c)
      hy (fun w => ?_) ⟨0,fun t => by simp [cj_one,commutatorElement_def,count_one]⟩ ?_ ?_
    · refine ⟨atom (index w-index v),fun t => ?_⟩
      rw [show cj t (cj w a) = cj (t*w) a by unfold cj;group,br_std,idx_mul,add_sub_assoc,scan_atom]
    · rintro w z hw hz ⟨c,hc⟩ ⟨d,hd⟩
      exact ⟨c+d,fun t => by rw [cj_mul,br_right f (hatom _) (inside _ hw) (inside _ hz),hc,hd,map_add]⟩
    · rintro w hw ⟨c,hc⟩
      exact ⟨-c,fun t => by rw [cj_inv,br_inv' f (hatom _) (inside _ hw),hc,map_neg]⟩
  · rintro w z hw hz ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,fun t => by rw [br_left f hw hz (inside _ hy),hc,hd,map_add]⟩
  · rintro w hw ⟨c,hc⟩
    exact ⟨-c,fun t => by rw [br_inv f hw (inside _ hy),hc,map_neg]⟩

def row (v : Plane) := cj (pick v) a
lemma row_mem (v : Plane) : row v ∈ D₁ := hatom _
def strip (v h : Plane) := row v * (row (v+h))⁻¹
lemma strip_mem (v h : Plane) : strip v h ∈ D₁ :=
  D₁.mul_mem (row_mem _) (D₁.inv_mem (row_mem _))

lemma br_row (v w : Plane) (t : P) :
    count f ⁅row v,cj t (row w)⁆ = sign f (index t+w-v) := by
  rw [row,row,show cj t (cj (pick w) a) = cj (t*pick w) a by unfold cj;group,
    br_std,idx_mul,picked,picked]

lemma br_strip (v h k : Plane) (t : P) :
    count f ⁅strip 0 h,cj t (strip v k)⁆ =
      sign f (index t+v) - sign f (index t+(v+k)) -
      (sign f (index t+(v-h)) - sign f (index t+(v+k-h))) := by
  rw [strip,zero_add,br_left f (row_mem _) (D₁.inv_mem (row_mem _)) (inside t (strip_mem _ _)),
    br_inv f (row_mem _) (inside _ (strip_mem _ _)), strip,cj_mul,cj_inv]
  simp only [br_right f (row_mem _) (inside _ (row_mem _)) (D₁.inv_mem (inside _ (row_mem _))),
    br_inv' f (row_mem _) (inside _ (row_mem _)),br_row,neg_zero,add_zero,add_assoc,sub_eq_add_neg]

end FiniteResidual.Shift
