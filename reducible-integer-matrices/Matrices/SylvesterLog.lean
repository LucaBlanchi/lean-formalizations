module

public import Matrices.SylvesterQR
public import Matrices.SylvesterNumeric
public import Matrices.FlagLogSmall

@[expose] public section


namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

abbrev PairedLogs (k l : ℕ) := ∀ i : Fin 2, Fin (![k,l] i+1) → ℝ

def pairedLogEquiv (k l : ℕ) :
    (Fin (k+1) → ℝ) × (Fin (l+1) → ℝ) ≃ᵐ PairedLogs k l :=
  (MeasurableEquiv.piFinTwo (fun i => Fin (![k,l] i+1) → ℝ)).symm

theorem pairedLogsIntegral (f : PairedLogs k l → ℝ≥0∞) :
    (∫⁻ t : Fin ((k+1)+(l+1)) → ℝ, f (pairedLogEquiv k l
      (fun i => t (i.castAdd (l+1)),fun j => t (j.natAdd (k+1))))) = ∫⁻ u, f u := by
  rw [lintegral_logCoordinateSplit (fun p => f (pairedLogEquiv k l p))]
  have he : MeasurePreserving (pairedLogEquiv k l) :=
    (volume_preserving_piFinTwo (fun i => Fin (![k,l] i+1) → ℝ)).symm
  exact he.lintegral_comp_emb (pairedLogEquiv k l).measurableEmbedding f

theorem pairedLogs_apply (x : Fin (k+1) → ℝ) (y : Fin (l+1) → ℝ) :
    pairedLogEquiv k l (x,y) 0 = x ∧ pairedLogEquiv k l (x,y) 1 = y := by
  have he : (pairedLogEquiv k l (x,y) 0, pairedLogEquiv k l (x,y) 1) = (x,y) :=
    (pairedLogEquiv k l).symm_apply_apply _
  exact Prod.mk.inj he

theorem pairedLogs_region {x : Fin (k+1) → ℝ} {y : Fin (l+1) → ℝ}
    {B D T : ℝ} (hd : |(∑ i, x i) + ∑ j, y j| ≤ D)
    (hx : ∀ i, |x i| ≤ B*log T) (hy : ∀ i, |y i| ≤ B*log T)
    (hg : ∀ i j : Fin (k+1), i.val+1=j.val → sqrt 3/2*exp (x i) ≤ exp (x j))
    (hf : ∀ i j : Fin (l+1), i.val+1=j.val → sqrt 3/2*exp (y i) ≤ exp (y j)) :
    pairedLogEquiv k l (x,y) ∈ flagLogRegion ![k,l] T B D := by
  obtain ⟨h0,h1⟩ := pairedLogs_apply x y
  refine ⟨?_,?_,?_⟩
  · rw [Fin.sum_univ_two,h0,h1]; exact hd
  · intro i
    fin_cases i
    · change ∀ j, |pairedLogEquiv k l (x,y) 0 j| ≤ _
      rw [h0]; exact hx
    · change ∀ j, |pairedLogEquiv k l (x,y) 1 j| ≤ _
      rw [h1]; exact hy
  · intro i
    fin_cases i
    · change ∀ p q : Fin (k+1), p.val+1=q.val →
        sqrt 3/2*exp (pairedLogEquiv k l (x,y) 0 p) ≤ exp (pairedLogEquiv k l (x,y) 0 q)
      rw [h0]; exact hg
    · change ∀ p q : Fin (l+1), p.val+1=q.val →
        sqrt 3/2*exp (pairedLogEquiv k l (x,y) 1 p) ≤ exp (pairedLogEquiv k l (x,y) 1 q)
      rw [h1]; exact hf

theorem pairedLogs_gaps {x : Fin (k+1) → ℝ} {y : Fin (l+1) → ℝ}
    {a : ℝ} (h : pairedLogEquiv k l (x,y) ∈ flagSmallGaps ![k,l] a) :
    (∀ i : Fin k, x i.succ - x i.castSucc ≤ a) ∧
    (∀ i : Fin l, y i.succ - y i.castSucc ≤ a) := by
  obtain ⟨h0,h1⟩ := pairedLogs_apply x y
  constructor
  · intro i
    rw [← h0]; exact h ⟨0,i⟩
  · intro i
    rw [← h1]; exact h ⟨1,i⟩

theorem pairedLogs_weight (x : Fin (k+1) → ℝ) (y : Fin (l+1) → ℝ) (T : ℝ) :
    flagGapWeight ![k,l] T (pairedLogEquiv k l (x,y)) =
      ENNReal.ofReal (gapWeight T (gapCoordinates k x).2) *
      ENNReal.ofReal (gapWeight T (gapCoordinates l y).2) := by
  obtain ⟨h0,h1⟩ := pairedLogs_apply x y
  rw [flagGapWeight,Fin.prod_univ_two,h0,h1]
  rfl

end
end Matrices
namespace Matrices
open Real Matrix MeasureTheory Filter
open scoped ENNReal
noncomputable section
variable {k l : ℕ}

def lowOrderMain (k l : ℕ) (D c : ℝ) :=
  ENNReal.ofReal (exp (((k+1+(l+1) : ℕ):ℝ)*D)) * lowOrderCoeff k l c

def lowOrderMajorant (k l : ℕ) (B D c T a δ : ℝ) (t : PairedLogs k l) :=
  let S := flagLogRegion ![k,l] T B D
  let G := flagGapWeight ![k,l] T
  ENNReal.ofReal δ * lowOrderMain k l D c * S.indicator G t +
    twoBlockCoeff (k+1) (l+1) D c * (S \ flagSmallGaps ![k,l] a).indicator G t

def lowOrderCutoff (k l : ℕ) (T ε : ℝ) := T^((((k+1)*(l+1):ℕ):ℝ)-ε)

theorem lowOrder_shear_bound (k l : ℕ) {c a ε δ : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hε : 0 < ε) (hδ : 0 < δ) (B D : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (t : Fin ((k+1)+(l+1)) → ℝ)
      (u : UpperPair (k+1) → ℝ) (v : UpperPair (l+1) → ℝ),
    let x := fun i : Fin (k+1) => t (i.castAdd (l+1))
    let y := fun j : Fin (l+1) => t (j.natAdd (k+1))
    twoBlockDensity (k := k+1) (l := l+1) t *
      (∫⁻ X, lowOrderSlice (k+1) (l+1) (lowOrderCutoff k l T ε) (B*log T) D (c*T)
        t (joinUpper (u,v,unitUpper u * X)) ∂matrixVolume (Fin (k+1)) (Fin (l+1))) ≤
    {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2}.indicator (fun _ =>
      {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2}.indicator (fun _ =>
        ENNReal.ofReal T ^ ((k+1)^2+(l+1)^2+(k+1)*(l+1)) *
        lowOrderMajorant k l B D c T a δ (pairedLogEquiv k l (x,y))) v) u := by
  filter_upwards [eventually_ge_atTop (1:ℝ),lowOrder_numeric k l hc ha hε hδ] with T ht hn
  intro t u v x y
  let J := lowOrderCutoff k l T ε
  by_cases hm : ∃ X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ,
      diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * X)) ∈
        twoBlockReductionDomain (k+1) (l+1) (B*log T) D
  · obtain ⟨X,hx⟩ := hm
    obtain ⟨h₁,h₂,_,ht',hd⟩ := (twoBlockReductionDomain_pullback t u v X _ _).mp hx
    obtain ⟨hu,hg⟩ := (reducedBlockShape_log_iff x u).mp h₁
    obtain ⟨hv,hh⟩ := (reducedBlockShape_log_iff y v).mp h₂
    have hu' : u ∈ {u : UpperPair (k+1) → ℝ | ∀ i, |u i| ≤ 1 / 2} := hu
    have hv' : v ∈ {v : UpperPair (l+1) → ℝ | ∀ i, |v i| ≤ 1 / 2} := hv
    have hsum : |(∑ i, x i) + ∑ j, y j| ≤ D := by rwa [Fin.sum_univ_add] at hd
    have hr := pairedLogs_region hsum (fun i => ht' _) (fun j => ht' _) hg hh
    rw [Set.indicator_of_mem hu',Set.indicator_of_mem hv',lowOrderMajorant]
    rw [mul_add]
    by_cases hsmall : pairedLogEquiv k l (x,y) ∈ flagSmallGaps ![k,l] a
    · refine le_trans ?_ le_self_add
      rw [Set.indicator_of_mem hr,pairedLogs_weight]
      obtain ⟨ha',hb'⟩ := pairedLogs_gaps hsmall
      have h := hn x y u v hu hv hg hh ha' hb'
      refine (mul_le_mul' (twoBlock_density_le (k := k+1) (l := l+1) t hd)
        (lowOrder_shear_subset t u v J (B*log T) D (c*T))).trans ?_
      rw [mul_assoc]
      refine (mul_le_mul_right h _).trans_eq ?_
      unfold lowOrderMain
      ac_rfl
    · refine le_trans ?_ le_add_self
      have hd' : pairedLogEquiv k l (x,y) ∈
          flagLogRegion ![k,l] T B D \ flagSmallGaps ![k,l] a := ⟨hr,hsmall⟩
      rw [Set.indicator_of_mem hd',pairedLogs_weight]
      have h := twoBlock_shear_bound t u v B D hc ht
      have hr' : (x,y) ∈ logRegion k l T B D (log 2) :=
        reduced_log_region hsum (fun i => ht' _) (fun j => ht' _)
          (fun i => hg _ _ rfl) (fun j => hh _ _ rfl)
      dsimp only at h
      rw [Set.indicator_of_mem hu',Set.indicator_of_mem hv',twoBlockWeight,
        Set.indicator_of_mem hr'] at h
      refine le_trans ?_ (h.trans_eq (by ac_rfl))
      apply mul_le_mul_right
      apply lintegral_mono
      intro Z
      unfold lowOrderSlice twoBlockSlice
      dsimp only
      by_cases hw : diagonal (exp ∘ t) * unitUpper (joinUpper (u,v,unitUpper u * Z)) ∈
          twoBlockReductionDomain (k+1) (l+1) (B*log T) D
      · rw [Set.indicator_of_mem hw,Set.indicator_of_mem hw]
        exact lowOrderCount_le _ _ _
      · rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem hw]
  · push Not at hm
    have hz (X : Matrix (Fin (k+1)) (Fin (l+1)) ℝ) :
        lowOrderSlice (k+1) (l+1) J (B*log T) D (c*T) t (joinUpper (u,v,unitUpper u * X)) = 0 :=
      Set.indicator_of_notMem (hm X) _
    unfold J at hz
    simp only [hz,lintegral_zero,mul_zero,zero_le]

end
end Matrices
