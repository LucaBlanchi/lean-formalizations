module

public import Proofs.Product

@[expose] public section

open Convexity
namespace ProductVolume.Singular
noncomputable section

abbrev Segment := StdSimplex ℝ (Fin 2)
abbrev Triangle := StdSimplex ℝ (Fin 3)

def segment (x : ℝ) : Segment :=
  StdSimplex.equivIcc.symm ⟨max 0 (min 1 x), by simp⟩

theorem segment_cont : Continuous segment := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
  apply continuous_pi
  intro i
  fin_cases i <;> simp [segment,StdSimplex.equivIcc_symm_apply] <;> fun_prop

theorem segment_param (x : Set.Icc (0:ℝ) 1) : segment x = StdSimplex.equivIcc.symm x := by
  unfold segment
  congr 1
  apply Subtype.ext
  exact (max_eq_right (le_min zero_le_one x.property.1)).trans (min_eq_right x.property.2)

@[simp] theorem segment_zero : segment 0 = StdSimplex.single 0 := by
  rw [← show (StdSimplex.equivIcc (.single (R := ℝ) 0) : ℝ) = 0 by simp]
  exact (segment_param _).trans (Equiv.symm_apply_apply _ _)

@[simp] theorem segment_one : segment 1 = StdSimplex.single 1 := by
  convert (segment_param (StdSimplex.equivIcc (.single (R := ℝ) (1 : Fin 2)))).trans
    (Equiv.symm_apply_apply _ _) using 2
  simp

def difference (s : Triangle) := s.weights 2 - s.weights 0

theorem diff_first (s : Segment) : difference (s.map (2 : Fin 3).succAbove) =
    (StdSimplex.equivIcc s : ℝ) - 1 := by
  obtain ⟨x,rfl⟩ := (StdSimplex.equivIcc (R' := ℝ)).symm.surjective s
  rw [Equiv.apply_symm_apply,StdSimplex.equivIcc_symm_apply,StdSimplex.map_duple]
  rw [show (2 : Fin 3).succAbove 0 = 0 by decide,show (2 : Fin 3).succAbove 1 = 1 by decide]
  simp [difference]

theorem diff_last (s : Segment) : difference (s.map (0 : Fin 3).succAbove) =
    (StdSimplex.equivIcc s : ℝ) := by
  obtain ⟨x,rfl⟩ := (StdSimplex.equivIcc (R' := ℝ)).symm.surjective s
  rw [Equiv.apply_symm_apply,StdSimplex.equivIcc_symm_apply,StdSimplex.map_duple]
  rw [show (0 : Fin 3).succAbove 0 = 1 by decide,show (0 : Fin 3).succAbove 1 = 2 by decide]
  simp [difference]

variable {X : Type*} [TopologicalSpace X]

def joinEdge (a b : C(Segment,X)) (h : a (.single 1) = b (.single 0)) :
    C(Triangle,X) where
  toFun s := if difference s ≤ 0 then a (segment (difference s + 1)) else b (segment (difference s))
  continuous_toFun := by
    have d : Continuous difference := by unfold difference; fun_prop
    exact Continuous.if_le (a.continuous.comp (segment_cont.comp (d.add continuous_const)))
      (b.continuous.comp (segment_cont.comp d)) d continuous_const
      (fun s he => by simp [he,h])

theorem join_first (a b : C(Segment,X)) (h : a (.single 1) = b (.single 0)) :
    (singular X).res (joinEdge a b h) (2 : Fin 3).succAbove = a := by
  ext s
  change joinEdge a b h (s.map (2 : Fin 3).succAbove) = a s
  have t := (StdSimplex.equivIcc s).property.2
  simp [joinEdge,diff_first,t,segment_param]

theorem join_last (a b : C(Segment,X)) (h : a (.single 1) = b (.single 0)) :
    (singular X).res (joinEdge a b h) (0 : Fin 3).succAbove = b := by
  ext s
  change joinEdge a b h (s.map (0 : Fin 3).succAbove) = b s
  have t := (StdSimplex.equivIcc s).property.1
  simp only [joinEdge,ContinuousMap.coe_mk,diff_last,segment_param,Equiv.symm_apply_apply]
  split
  · rename_i hle
    have e : StdSimplex.equivIcc s = 0 := Subtype.ext (le_antisymm hle t)
    have es : s = .single 0 := StdSimplex.equivIcc.injective (by rw [e]; simp)
    simp [h,es]
  · rfl

end
end ProductVolume.Singular
