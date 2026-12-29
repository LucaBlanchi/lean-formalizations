module

public import Proofs.Triangle

@[expose] public section
open Convexity
namespace ProductVolume.Singular
noncomputable section
open Chain
variable {X : Type*} [TopologicalSpace X]

def edgeValues (h : Co (singular X) 2) (x : X) : Set ℝ :=
  {z | ∃ e : C(Segment,X), e (.single 1) = x ∧ h (basis e) = z}

def potential (h : Co (singular X) 2) (x : X) : ℝ := sSup (edgeValues h x)

theorem potential_ineq (h : Co (singular X) 2) (hc : Closed h) (hb : BoundedBy h 1)
    (e : C(Segment,X)) :
    potential h (e (.single 0)) ≤ potential h (e (.single 1)) - h (basis e) := by
  refine csSup_le ?_ ?_
  · let a := ContinuousMap.const Segment (e (.single 0))
    exact ⟨_,a,rfl,rfl⟩
  rintro z ⟨a,ha,rfl⟩
  let t := joinEdge a e ha
  let b := (singular X).res t (1 : Fin 3).succAbove
  have he : b (StdSimplex.single 1) = e (.single 1) := by
    conv_rhs => rw [← join_last a e ha]
    change t (StdSimplex.map (1 : Fin 3).succAbove (.single 1)) =
      t (StdSimplex.map (0 : Fin 3).succAbove (.single 1))
    rw [StdSimplex.map_single,StdSimplex.map_single,
      show (1 : Fin 3).succAbove 1 = (0 : Fin 3).succAbove 1 by decide]
  have z := hc (basis t)
  rw [bd_basis, Fin.sum_univ_three] at z
  change h ((-1:ℝ)^(0 : Fin 3).val • basis ((singular X).res (joinEdge a e ha) (0 : Fin 3).succAbove) +
    (-1:ℝ)^(1 : Fin 3).val • basis b +
    (-1:ℝ)^(2 : Fin 3).val • basis ((singular X).res (joinEdge a e ha) (2 : Fin 3).succAbove)) = 0 at z
  rw [join_last,join_first] at z
  norm_num [Fin.val_ofNat] at z
  have s : h (basis b) ≤ potential h (e (.single 1)) := by
    refine le_csSup ?_ ⟨b,he,rfl⟩
    refine ⟨1,?_⟩
    rintro y ⟨c,_,rfl⟩
    exact (abs_le.mp (hb c)).2
  linarith

theorem edge_formula (h : Co (singular X) 2) (hc : Closed h) (hb : BoundedBy h 1)
    (e : C(Segment,X)) :
    alternating h (basis e) = potential (alternating h) (e (.single 1)) -
      potential (alternating h) (e (.single 0)) := by
  have s := potential_ineq _ (alt_closed h hc) (alt_bound h hb) e
  let v := (singular X).res e (Equiv.swap (0 : Fin 2) 1)
  have z := potential_ineq _ (alt_closed h hc) (alt_bound h hb) v
  have hv (i : Fin 2) : v (StdSimplex.single i) = e (.single (Equiv.swap 0 1 i)) :=
    congrArg e (StdSimplex.map_single i (Equiv.swap 0 1))
  rw [hv,hv,Equiv.swap_apply_left,Equiv.swap_apply_right] at z
  have b : alternating h (basis v) = - alternating h (basis e) :=
    eval_swap (K := singular X) h e 0 1 (by decide)
  rw [b] at z
  linarith

theorem degree_one (x : C (singular X) 2) (hx : bd (singular X) 1 x = 0) :
    volume (singular X) 2 x = 0 := by
  obtain ⟨h,hc,hb,he⟩ := norming x
  let u : Co (singular X) 1 := Finsupp.linearCombination ℝ
    (fun z : (singular X).obj 1 => potential (alternating h) (z (.single 0)))
  have hu (z : (singular X).obj 1) : u (basis z) = potential (alternating h) (z (.single 0)) := by
    unfold u basis
    rw [Finsupp.linearCombination_single,one_smul]
  have e : alternating h = u.comp (bd (singular X) 1) := by
    refine lin_ext ?_
    intro z
    rw [LinearMap.comp_apply,bd_basis,Fin.sum_univ_two,map_add,map_smul,map_smul,hu,hu]
    have hv (i : Fin 2) : ((singular X).res z i.succAbove) (.single 0) =
        z (.single (i.succAbove 0)) := congrArg z (StdSimplex.map_single _ _)
    rw [hv,hv,show (0 : Fin 2).succAbove 0 = 1 by decide,show (1 : Fin 2).succAbove 0 = 0 by decide]
    simpa [sub_eq_add_neg] using edge_formula h hc hb z
  rw [← he, ← alt_cycles h hc x hx]
  change alternating h x = 0
  rw [e,LinearMap.comp_apply,hx,map_zero]

end
end ProductVolume.Singular
