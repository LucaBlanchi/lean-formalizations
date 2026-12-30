module

public import Proofs.ComplexCircuit

/-! Address routing. One fixed idle lane carries the real workspace.
The same input-independent basis change scatters and gathers a query. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Coordinate
open Finset Probe
open scoped Classical
variable {W A : Type} [Fintype W] [Fintype A] {t : ℕ}

def put (A : Type) : Vec W →ₗ[ℝ] Vec (Option A × W) where
  toFun := fun v i => if i.1 = none then v i.2 else 0
  map_add' := by intros;ext;simp;split <;>simp
  map_smul' := by intros;ext;simp

def scatter (P : Oracle A W) : Vec W →ₗ[ℝ] Vec (Option A × W) where
  toFun := fun v i => sector P i.1 v i.2
  map_add' := by intros;ext;simp
  map_smul' := by intros;ext;simp

omit [Fintype W] [Fintype A] in
theorem extract_lane (v : Vec W) (i : Option A) :
    lane (put A v) i = if i = none then v else 0 := by
  cases i <;>rfl

theorem put_inner (A : Type) [Fintype A] (u v : Vec W) :
    inner (put A u) (put A v) = inner u v := by
  rw [lane_inner]
  simp [extract_lane,Fintype.sum_option]

theorem scatter_inner (P : Oracle A W) (u v : Vec W) :
    inner (scatter P u) (scatter P v) = inner u v := by
  rw [lane_inner]
  conv_rhs => rw [← decompose P u,← decompose P v,sum_left]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_right,sum_eq_single i]
  · rfl
  · intro j _ hj;exact orth P i j hj.symm _ _
  simp

theorem routing (P : Oracle A W) :
    ∃ G : Gate (Option A × W),∀ v,G.act (put A v) = scatter P v := by
  obtain ⟨G,hG⟩ := Moment.align (fun i => put A (basis i : Vec W)) (fun i => scatter P (basis i))
    (by funext i j; simp [Moment.gram,put_inner,scatter_inner])
  refine ⟨G,fun v => ?_⟩
  have e : v = ∑ i,v i • basis i := by ext;simp [Finset.sum_apply,basis]
  rw [e,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,map_smul,map_smul,hG]

theorem signal (P : Oracle A W) (x : Cube A) (v : Vec W) (i : Option A) :
    sector P i (P.step x v) = letter x i • sector P i v := by
  cases i with
  | some i => exact P.projected x i v
  | none =>
    simp only [sector,letter,one_smul,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.sum_apply,Oracle.projected]
    simp only [Oracle.step,sub_smul,one_smul,sum_sub_distrib]
    abel

theorem free_act (A : Type) [Fintype A] (G : Gate W) (v : Vec W) :
    (gates (fun _ : Option A => G)).act (put A v) = put A (G.act v) := by
  funext ⟨i,j⟩
  change G.act (lane (put A v) i) j = lane (put A (G.act v)) i j
  rw [extract_lane,extract_lane]
  split <;>simp

theorem simulate {U : CircuitFn A W} (h : Circuit A W t U) :
    ∃ V, CCircuit A (Option A × W) t V ∧
      ∀ x v,V x (extendState (put A v)) = extendState (put A (U x v)) := by
  induction h with
  | start => exact ⟨_,.start,fun _ _ => rfl⟩
  | free _ G ih =>
    obtain ⟨V,hV,he⟩ := ih
    refine ⟨_,hV.free (gates (fun _ : Option A => G)).complexify,fun x v => ?_⟩
    rw [he,Gate.complex_act,free_act]
  | @query q U _ P ih =>
    obtain ⟨V,hV,he⟩ := ih
    obtain ⟨G,hG⟩ := routing P
    refine ⟨_,((hV.free G.complexify).query Prod.fst).free G.reverse.complexify,fun x v => ?_⟩
    rw [he,Gate.complex_act,hG]
    have eq : (fun i : Option A × W => (letter x i.1:ℂ)*extendState (scatter P (U x v)) i)
        = extendState (scatter P (P.step x (U x v))) := by
      funext i
      simp [extendState,scatter,signal]
    rw [eq,Gate.complex_act,← hG,G.reversed]

end ParityComposition.Coordinate
