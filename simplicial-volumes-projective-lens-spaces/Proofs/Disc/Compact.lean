module

public import Proofs.Disc.Upper

/-! Compactness of the finite-coordinate sphere and closed hemispheres. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma sphere_compact (N : ℕ) : CompactSpace (Sphere N) := by
  let S := {x : Pt | Fits N x ∧ square N x = 1}
  have h : IsClosed S := by
    simp only [S,Fits,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const) (isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_eq
        (Complex.continuous_im.comp (continuous_apply i)) continuous_const)) ?_
    exact isClosed_eq (show Continuous (square N) by unfold square;fun_prop) continuous_const
  have g : IsCompact {x : Pt | ∀ i, x i ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply isCompact_iff_compactSpace.mp
  apply g.of_isClosed_subset h
  intro x e i
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases lt_or_ge i N with v|v
  · have t : ‖x i‖^2 ≤ 1 := (single_le_sum (f:=fun i => ‖x i‖^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr v)).trans_eq e.2
    nlinarith
  simp [e.1.1 i (by omega)]

lemma disc_compact (r : ℕ) [NeZero r] : CompactSpace (Disc r) := by
  let := sphere_compact 3
  let := sphere_compact 4
  unfold Disc
  infer_instance

lemma hemi_closed (j : Bool) : IsClosed (hemi j) := by
  have e : Continuous (fun x : Sphere 3 => (x.val 1).re) := Complex.continuous_re.comp
    ((continuous_apply 1).comp continuous_subtype_val)
  exact isClosed_le continuous_const (show Continuous (heightD j) by
    unfold heightD;split_ifs;exact e;exact e.neg)

end CyclicBar.Geo
