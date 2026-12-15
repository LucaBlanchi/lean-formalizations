module

public import Matrices.AdelicAdditiveRootEdge
public import Matrices.PrescribedCoupledLayers

@[expose] public section

namespace Matrices.Prescribed.Factors
open NumberField MeasureTheory Matrix Polynomial
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
variable {n r D : ℕ} (F : Factors n r) (w : Columns n r)
  {T L R : ℝ} {s t : Fin (countActive w)}

local instance factRoot (i : Fin r) : Fact (Irreducible (F.p i)) := ⟨F.irred i⟩

abbrev profileField (s : Fin (countActive w)) := AdjoinRoot (F.p (primary w s))

abbrev profileIndices (s : Fin (countActive w)) :
    Fin (F.dims w s) ≃ Fin (length w s) × FiniteIndex (F.profileField w s) :=
  rootIndices (F.monic (primary w s)) (length w s)

theorem profile_edge (a : F.Inputs w T) (hst : t.val = s.val+1)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (hqL : ∀ i, (q i:ℝ) ≤ L^D)
    (hp : ∀ i, ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = F.p i ∧ P.natDegree ≤ n ∧
      ∀ k,|(P.coeff k : ℝ)| ≤ L^D)
    (hL : 0 < L)
    (g : Layers (F.dims w)) (hg : ∀ i, LayerTest (F.standardBlock w i) L (g i))
    (hgr : ∀ i, Representative (q (primary w i)) (g i)) :
    ∃ G : AdelicGL (F.profileField w s) (length w s) →
      AdelicGL (F.profileField w t) (length w t) → ℝ≥0∞,
      PhysicalEdge n D R L (F.profileField w s) (length w s)
        (chainBand (F.profileField w t) (length w t) R L) G ∧
      ∀ x y, F.labelCost w s t (g s * layerAction (F.profileIndices w s) x)
        (g t * layerAction (F.profileIndices w t) y) L =
        ENNReal.ofReal (2*L)^(F.dims w s * F.dims w t) * G x y := by
  by_cases he : primary w s = primary w t
  · have hd : F.dims w s ≤ n := (Finset.single_le_sum (f:=F.dims w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (inputs_size a)
    have hlen : length w t ≤ length w s := by
      have h := (active_lt w s t).mp (by omega)
      have hd' := (h.resolve_left (by rw [he];exact lt_irrefl _)).2
      unfold length
      have hm : ∀ i j k, j ≤ k → w i k ≤ w i j := by
        rw [← (F.inputs_prop w T a).2.2]
        exact fun _ _ _ h => primaryColumn_antitone _ _ h
      rw [he]
      exact hm _ _ _ hd'.le
    obtain ⟨P,hP,hdeg,hcoeff⟩ := hp (primary w s)
    have hhr : Representative (q (primary w s)) (g t) := by rw [he]; exact hgr _
    exact root_primary_edge (F.monic (primary w s)) (F.monic (primary w t)) (congrArg F.p he)
      hlen hd (g s) (g t) (hg s) (hg t) (hq _) (hqL _) (hgr s) hhr
      P hP hdeg hcoeff hL _ (F.isFrameCost w he)
  · exact ⟨fun _ _ => 1,PhysicalEdge.boundary _,fun _ _ => F.labelCost_distinct w he _ _ L⟩

end
end Matrices.Prescribed.Factors
