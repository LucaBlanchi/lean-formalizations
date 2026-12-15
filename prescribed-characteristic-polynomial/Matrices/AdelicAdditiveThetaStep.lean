module

public import Matrices.AdelicAdditiveLayerStep
public import Matrices.AdelicAdditiveTheta

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A

local notation "a" => upperLayerL (n:=n) (h:=h) m
local notation "b" => upperLayerR (n:=n) (h:=h) m

theorem shortTheta_step
    (Z : BlockFamily m K)
    (hs : ∀ i : Fin n,
      let l := windowL h i.castSucc
      let l' := windowL h i.succ
      let j := windowR h i.castSucc
      let j' := windowR h i.succ
      OffsetStep (Z l l) (Z l' l') (Z j j) (Z j' j') (Z l l') (Z j j'))
    (f : BlockTest m K) (hf : ∀ i j, Measurable (f i j)) :
    shortTheta Z (h+2+1) f = shortTheta Z (h+2) f *
      ∏ i : Fin n, ∫⁻ x, f (windowL h i.castSucc) (windowR h i.succ) x ∂rectHaar K (a i) (b i) := by
  let g (i : Fin n) := f (windowL h i.castSucc) (windowR h i.succ)
  let F (x : AdelicLayer a b K) := ∏ i : Fin n, g i (x i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    (hf _ _).comp (measurable_pi_apply i)
  have hσ : ∀ i : Fin n, SigmaFinite (rectHaar K (a i) (b i)) := fun i => adelicRectHaar_sigmaFinite K (a i) (b i)
  have hi : (∫⁻ x, F x ∂layerAddHaar a b K) = ∏ i, ∫⁻ x, g i x ∂rectHaar K (a i) (b i) :=
    @lintegral_fin_prod n (fun i => RectAdelic K (a i) (b i)) _ (fun i => rectHaar K (a i) (b i)) hσ g (fun i => hf _ _)
  have H := truncated_layer_mean Z hs (shortTest (h+2) f)
    (fun z => shortTest_measurable _ f hf _) (shortTest_congr _ _) F hF
  rw [hi] at H
  refine Eq.trans ?_ H
  apply lintegral_congr
  intro u
  refine Eq.trans ?_ (layer_step_sum Z u (shortTest (h+2) f) (shortTest_congr _ _) F)
  apply tsum_congr
  intro z
  exact prod_next_layer (n:=n) (h:=h)
    (fun ij => f ij.1 ij.2 (upperConj (mapBlocks φ z.val) u ij.1 ij.2))
    (fun ij => ij.1 < ij.2) (fun i j hij => by change i < j; omega)

def OffsetConditions {r : ℕ} {m : Fin r → ℕ} (Z : BlockFamily m K) : Prop :=
  ∀ i j k l : Fin r, j.val=i.val+1 → k.val ≥ j.val → l.val=k.val+1 →
    OffsetStep (Z i i) (Z j j) (Z k k) (Z l l) (Z i j) (Z k l)

theorem shortTheta_induction {r : ℕ} {m : Fin r → ℕ}
    (Z : BlockFamily m K) (hs : OffsetConditions Z)
    (f : BlockTest m K) (hf : ∀ i j, Measurable (f i j))
    (d : ℕ) (hd : d+2 ≤ r+1) :
    shortTheta Z (d+2) f = shortTheta Z 2 f * longCost (d+2) f := by
  induction d with
  | zero =>
    have he : longPairs r (0+2) = ∅ := by
      ext ij
      simp only [longPairs,Finset.mem_filter,Finset.notMem_empty,iff_false]
      omega
    rw [longCost,he,Finset.prod_empty,mul_one]
  | succ h ih =>
    have hp := ih (by omega)
    obtain ⟨n,hr⟩ := Nat.exists_eq_add_of_le (show h+2 ≤ r by omega)
    rw [show h+2+n=n+h+2 by omega] at hr
    subst r
    have H := shortTheta_step (n:=n) (h:=h) Z
      (fun i => hs _ _ _ _ rfl (by simp [windowL,windowR]) (by simp [windowR];omega)) f hf
    rw [show h+1+2=h+2+1 by omega,H,hp,mul_assoc]
    congr 1
    exact (prod_next_layer (n:=n) (h:=h)
      (fun ij => ∫⁻ x, f ij.1 ij.2 x ∂rectHaar K (m ij.1) (m ij.2))
      (fun ij => 2 ≤ ij.2.val-ij.1.val) (fun i j hij => by change 2 ≤ j.val - i.val;omega)).symm

theorem upperLayer_extraction {r : ℕ} {m : Fin r → ℕ} (hr : 0 < r)
    (Z : BlockFamily m K) (hs : OffsetConditions Z)
    (f : BlockTest m K) (hf : ∀ i j, Measurable (f i j)) :
    shortTheta Z (r+1) f = shortTheta Z 2 f * longCost (r+1) f := by
  simpa only [show r-1+2=r+1 by omega] using shortTheta_induction Z hs f hf (r-1) (by omega)

end
end Matrices.Prescribed
