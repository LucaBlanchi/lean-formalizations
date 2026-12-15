module

public import Matrices.QRSphereMass
public import Matrices.QRInvariantIntegral
public import Matrices.SeparationOrder

@[expose] public section


/-! The square QR integral in ordinary triangular coordinates. The first row is separated
from the remaining upper triangle by a volume-preserving permutation of entries. -/
namespace Matrices
open MeasureTheory Submodule Metric Set Module
open scoped ENNReal
noncomputable section

variable {n : ℕ}

def qrJoinIndex : Fin n ⊕ UpperPair n ≃ UpperPair (n+1) :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨(0,j.succ),Fin.succ_pos j⟩)
    (fun p => ⟨(p.val.1.succ,p.val.2.succ),Fin.succ_lt_succ_iff.mpr p.property⟩)) (by
      constructor
      · rintro (i|⟨⟨i,j⟩,h⟩) (l|⟨⟨l,m⟩,g⟩) he <;> simp_all [eq_comm (a := (0 : Fin (n+1)))]
      · rintro ⟨⟨i,j⟩,h⟩
        change i < j at h
        cases j using Fin.cases with
        | zero => exact (not_lt_of_ge (Fin.zero_le i) h).elim
        | succ j =>
          cases i using Fin.cases with
          | zero => exact ⟨.inl j,rfl⟩
          | succ i => exact ⟨.inr ⟨(i,j), Fin.succ_lt_succ_iff.mp h⟩,rfl⟩)

def qrJoin : ((Fin n → ℝ) × (UpperPair n → ℝ)) ≃ᵐ (UpperPair (n+1) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ UpperPair n => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' qrJoinIndex (MeasurableEquiv.refl ℝ))

theorem qrJoin_preserving : MeasurePreserving (qrJoin (n := n)) :=
  (volume_preserving_arrowCongr' qrJoinIndex (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp (volume_measurePreserving_sumPiEquivProdPi_symm _)

theorem qrJoin_apply (c : Fin n → ℝ) (d : UpperPair n → ℝ) (i : Fin n ⊕ UpperPair n) :
    qrJoin (c,d) (qrJoinIndex i) = Sum.elim c d i := by
  change Sum.elim c d (qrJoinIndex.symm (qrJoinIndex i)) = _
  rw [Equiv.symm_apply_apply]

def qrWeight (a : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val))

theorem qrWeight_measurable : Measurable (qrWeight (n := n)) :=
  (Finset.measurable_fun_prod _ fun i _ =>
    (measurable_pi_apply i).pow_const (n - 1 - i.val)).ennreal_ofReal

theorem qrWeight_cons (a : ℝ) (ha : 0 < a) (b : Fin n → ℝ) :
    qrWeight (Fin.cons a b : Fin (n+1) → ℝ) = ENNReal.ofReal (a ^ n) * qrWeight b := by
  unfold qrWeight
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    ENNReal.ofReal_mul (pow_nonneg ha.le _)]
  simp only [Fin.cons_succ, Fin.val_succ, Nat.sub_sub, Nat.add_comm]

def qrFlat (G : (Fin n → ℝ) → (UpperPair n → ℝ) → ℝ≥0∞) :=
  ∫⁻ a in {a : Fin n → ℝ | ∀ i, 0 < a i}, qrWeight a * ∫⁻ c, G a c

theorem qrFlat_succ {G : (Fin (n+1) → ℝ) → (UpperPair (n+1) → ℝ) → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    qrFlat G = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a ^ n) *
      ∫⁻ c : Fin n → ℝ, qrFlat (n := n) (fun b d => G (Fin.cons a b) (qrJoin (c,d))) := by
  let f := fun a => qrWeight a * ∫⁻ c, G a c
  have hf : Measurable f := qrWeight_measurable.mul hG.lintegral_prod_right'
  have hs : MeasurableSet {a : Fin (n+1) → ℝ | ∀ i, 0 < a i} :=
    measurableSet_setOfPred.mpr (by fun_prop)
  let cons := fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n+1) → ℝ)
  have hc : MeasurePreserving cons := volume_preserving_cons
  have hp : cons ⁻¹' {a | ∀ i, 0 < a i} = Ioi (0 : ℝ) ×ˢ {b | ∀ i, 0 < b i} := by
    ext x
    simp [cons, Fin.forall_fin_succ]
  unfold qrFlat
  rw [← hc.setLIntegral_comp_preimage hs hf, hp, Measure.volume_eq_prod,
    setLIntegral_prod (fun p => f (cons p)) (hf.comp hc.measurable).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have hm : Measurable (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (UpperPair n → ℝ) =>
      G (Fin.cons a z.1.2) (qrJoin (z.1.1,z.2))) :=
    hG.comp ((volume_preserving_cons.measurable.comp
      (measurable_const.prodMk measurable_fst.snd)).prodMk
        (qrJoin.measurable.comp (measurable_fst.fst.prodMk measurable_snd)))
  have hs' : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      qrWeight z.2 * ∫⁻ d, G (Fin.cons a z.2) (qrJoin (z.1,d))) :=
    (qrWeight_measurable.comp measurable_snd).mul hm.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun c b => qrWeight b * ∫⁻ d, G (Fin.cons a b) (qrJoin (c,d)))
    hs'.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro b
  change qrWeight (Fin.cons a b : Fin (n+1) → ℝ) * (∫⁻ z, G (Fin.cons a b) z) = _
  have hx : Measurable (fun z : (Fin n → ℝ) × (UpperPair n → ℝ) =>
      G (Fin.cons a b) (qrJoin z)) := hG.comp (measurable_const.prodMk qrJoin.measurable)
  rw [qrWeight_cons a ha, mul_assoc, qrJoin_preserving.lintegral_map_equiv _ qrJoin,
    Measure.volume_eq_prod, lintegral_prod (fun z => G (Fin.cons a b) (qrJoin z)) hx.aemeasurable,
    lintegral_const_mul' (qrWeight b) _ ENNReal.ofReal_ne_top]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def qrEntry (a : Fin n → ℝ) (c : UpperPair n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then c ⟨(i,j),h⟩ else if i = j then a i else 0

def qrTriColumns (v : Fin n → E) (a : Fin n → ℝ) (c : UpperPair n → ℝ) (j : Fin n) :=
  ∑ i, qrEntry a c i j • v i

theorem qrTriColumns_cons (v : Fin (n+1) → E)
    (w : Fin n → (ℝ ∙ v 0)ᗮ) (hw : ∀ i, (w i : E) = v i.succ)
    (a : ℝ) (b c : Fin n → ℝ) (d : UpperPair n → ℝ) :
    qrTriColumns v (Fin.cons a b) (qrJoin (c,d)) =
      Fin.cons (a • v 0) (fun j => c j • v 0 + ((qrTriColumns (E := ↥(ℝ ∙ v 0)ᗮ) w b d j) : E)) := by
  funext j
  unfold qrTriColumns
  rw [Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [qrEntry]
  | succ j =>
    rw [Fin.cons_succ, Submodule.coe_sum]
    congr 1
    · simp only [qrEntry, Fin.succ_pos, dite_true]
      exact congrArg (· • v 0) (qrJoin_apply c d (.inl j))
    · apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.coe_smul_of_tower,hw]
      congr 1
      by_cases h : i < j
      · simp only [qrEntry, Fin.succ_lt_succ_iff.mpr h, h, dite_true]
        exact qrJoin_apply c d (.inr ⟨(i,j),h⟩)
      · simp [qrEntry,h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_qrTriColumns (v : Fin n → E) :
    Measurable (Function.uncurry (qrTriColumns v)) := by
  apply Measurable.of_eval
  intro j
  simp only [Function.uncurry, qrTriColumns]
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.smul _ measurable_const
  unfold qrEntry
  split_ifs <;> fun_prop

theorem qrFlat_zero (G : (Fin 0 → ℝ) → (UpperPair 0 → ℝ) → ℝ≥0∞) :
    qrFlat G = G 0 0 := by
  have : IsEmpty (UpperPair 0) := ⟨fun i => Fin.elim0 i.val.1⟩
  have h : {a : Fin 0 → ℝ | ∀ i, 0 < a i} = univ := by ext; simp
  rw [qrFlat,h, Measure.restrict_univ, Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => ℝ) 0,
    lintegral_dirac, Measure.volume_pi_eq_dirac (α := fun _ : UpperPair 0 => ℝ) 0, lintegral_dirac]
  simp [qrWeight]

theorem qr_triangular_integral (v : Fin n → E) (hv : Orthonormal ℝ v)
    (hd : finrank ℝ E = n) {F : (Fin n → E) → ℝ≥0∞}
    (hF : Measurable F) (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e ∘ x) = F x) :
    (∫⁻ x, F x) = qrSphereMass n * qrFlat (fun a c => F (qrTriColumns v a c)) := by
  induction n generalizing E with
  | zero =>
    rw [qrFlat_zero, qrSphereMass_zero, one_mul,
      Measure.volume_pi_eq_dirac (α := fun _ : Fin 0 => E) Fin.elim0, lintegral_dirac]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    let u : sphere (0 : E) 1 := ⟨v 0, by simp [hv.1]⟩
    let w : Fin n → (ℝ ∙ u.val)ᗮ := fun i =>
      ⟨v i.succ, mem_orthogonal_singleton_iff_inner_right.mpr (hv.2 (Fin.succ_pos i).ne)⟩
    have hw : Orthonormal ℝ w := by
      exact ⟨fun i => hv.1 i.succ, fun i j h => hv.2 (fun he => h (Fin.succ_injective _ he))⟩
    have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere u)] at he
    have hdim : finrank ℝ (ℝ ∙ u.val)ᗮ = n := by omega
    have hg : Measurable (Function.uncurry (fun a c => F (qrTriColumns v a c))) :=
      hF.comp (measurable_qrTriColumns v)
    rw [qr_invariant_step u hF hinv, qrSphereMass_succ hd, qrFlat_succ hg,
      hd, Nat.add_sub_cancel, mul_assoc (_ * _) (qrSphereMass n)]
    congr 1
    rw [← lintegral_const_mul' _ _ (qrSphereMass_ne_top n)]
    apply lintegral_congr
    intro a
    rw [mul_left_comm (qrSphereMass n), ← lintegral_const_mul' _ _ (qrSphereMass_ne_top n)]
    congr 1
    apply lintegral_congr
    intro c
    let G := fun z : Fin n → (ℝ ∙ u.val)ᗮ =>
      F (Fin.cons (a • u.val) (fun j => c j • u.val + (z j : E)))
    have hm : Measurable G := hF.comp (measurable_qr_tail u a (fun j => unitLine u (c j)))
    rw [ih w hw hdim hm (qr_tail_invariant hinv u a c)]
    congr 2
    funext b d
    rw [qrTriColumns_cons v w (fun _ => rfl)]

theorem qrInvariantIntegral_triangular (v : Fin n → E) (hv : Orthonormal ℝ v)
    (hd : finrank ℝ E = n) {F : (Fin n → E) → ℝ≥0∞}
    (hF : Measurable F) (hinv : ∀ (e : E ≃ₗᵢ[ℝ] E) x, F (e ∘ x) = F x) :
    qrInvariantIntegral n E F = qrSphereMass n *
      ∫⁻ a in {a : Fin n → ℝ | ∀ i, 0 < a i},
        ENNReal.ofReal (∏ i, a i ^ (n - 1 - i.val)) * ∫⁻ c, F (qrTriColumns v a c) :=
  (qrInvariantIntegral_eq_lintegral hd.ge hF hinv).trans (qr_triangular_integral v hv hd hF hinv)

end
end Matrices
