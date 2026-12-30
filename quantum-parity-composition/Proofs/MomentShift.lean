module

public import Proofs.MomentPad
import Mathlib.Tactic.Linarith

/-! A clock turns the list of dual transitions into one tuple of
contractions on a common space. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Moment
open Finset
open scoped Classical
variable {A X : Type} [Fintype A] [Fintype X] {t : ℕ}

def lane (j : Fin (t+1)) (v : Vec X) : Vec (Fin (t+1) × X) :=
  fun i => if j=i.1 then v i.2 else 0

theorem lane_inner (j : Fin (t+1)) (u v : Vec X) :
    inner (lane j u) (lane j v) = inner u v := by
  simp [inner,lane,Fintype.sum_prod_type]

def shift (D : Fin t → Op X) : Op (Fin (t+1) × X) where
  toFun := fun v i => Fin.cases 0 (fun j => D j (fun x => v (j.castSucc,x)) i.2) i.1
  map_add' v w := by
    funext ⟨i,x⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have e : (fun y => (v+w) (j.castSucc,y)) =
          (fun y => v (j.castSucc,y)) + (fun y => w (j.castSucc,y)) := rfl
      simp only [Fin.cases_succ,e,map_add]
      rfl
  map_smul' c v := by
    funext ⟨i,x⟩
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have e : (fun y => (c • v) (j.castSucc,y)) = c • (fun y => v (j.castSucc,y)) := rfl
      simp only [Fin.cases_succ,e,map_smul]
      rfl

omit [Fintype X] in
theorem shift_lane (D : Fin t → Op X) (j : Fin t) (v : Vec X) :
    shift D (lane j.castSucc v) = lane j.succ (D j v) := by
  funext ⟨i,x⟩
  cases i using Fin.cases with
  | zero => simp [shift,lane]
  | succ k =>
    by_cases h : j=k
    · subst k;simp [shift,lane]
    simp [shift,lane,h,←Pi.zero_def]

omit [Fintype A] in
theorem shift_contract {D : Fin t → Option A → Op X} (hd : ∀ j,contractive (D j)) :
    contractive (fun i => shift (fun j => D j i)) := by
  intro i v
  simp only [inner,Fintype.sum_prod_type]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,Fin.cases_zero,Fin.cases_succ,zero_mul,
    sum_const_zero,zero_add]
  exact (sum_le_sum fun j _ => hd j i (fun x => v (j.castSucc,x))).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_self_nonneg _))

omit [Fintype A] in
theorem shift_read {B : Fin (t+1) → Op (Cube A)} {D : Fin t → Option A → Op (Cube A)}
    (he : ∀ j : Fin t,∀ i v,D j i (B j.castSucc v) = B j.succ (twist i v))
    (l : List (Option A)) (j : Fin (t+1)) (h : l.length=j.val) :
    runWord (fun i => shift (fun j => D j i)) l (lane 0 (B 0 1)) = lane j (B j (word l)) := by
  induction l generalizing j with
  | nil =>
    have e : j=0 := Fin.ext h.symm
    subst j;rfl
  | cons i l ih =>
    let k : Fin t := ⟨l.length,by simp at h;omega⟩
    have e : j=k.succ := Fin.ext h.symm
    rw [e]
    change shift (fun j => D j i) (runWord _ l _) = _
    rw [ih k.castSucc rfl,shift_lane,he]
    rfl

theorem certificate {p : Vec (Cube A)} (h : FourierBound p t 1) :
    ∃ w : Witness (Cube A) (Stage A t),report tick w = wanted t p := by
  apply flow
  intro P hp
  obtain ⟨B,D,hb,hd,he⟩ := hp.factorize
  let j := Fin.last t
  let μ (x) := inner (B j p) (B j (basis x))
  have hm (v) : inner μ v = inner (B j p) (B j v) := by
    have e : v = ∑ x,v x • basis x := by ext;simp [basis,Finset.sum_apply]
    conv_rhs => rw [e,map_sum,sum_right]
    exact sum_congr rfl fun x _ => by rw [map_smul,scale_right,mul_comm]
  rw [←hb,←hb,←lane_inner j,←lane_inner 0 (B 0 _)]
  refine test ((Probe.duality _ _).mp h) (μ:=μ) (shift_contract hd) ?_ ?_
  · intro l hl
    rw [shift_read he l j hl,lane_inner,hm]
  rw [hm,lane_inner]

end ParityComposition.Moment
