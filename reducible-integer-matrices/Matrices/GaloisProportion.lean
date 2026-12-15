module

public import Matrices.QuadraticProportion
public import Matrices.JointGaloisEquiv
public import Matrices.BadFlagEncoding
public import Matrices.FlagSieveCoordinateUpper

@[expose] public section


namespace Matrices
open Matrix Module Real MeasureTheory Polynomial Filter
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ}

theorem badFlagCountFin_integral (d : Fin r → ℕ) (T B D c : ℝ) :
    (∫⁻ A in qrUpper ⁻¹' flagReductionDomain d T B D, badFlagCountFin (flagSizes d) (c*T) A
      ∂matrixVolume _ _) = badFlagCoordinateIntegral d B D c T := by
  let m := flagSizes d
  let S := flagReductionDomain d T B D
  rw [badFlagCountFin_qr _ _ (flagReductionDomain_measurable ..), badFlagCoordinateIntegral]
  congr 1
  rw [← lintegral_indicator (flagLogRegion_measurable ..)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ flagLogRegion d T B D
  · rw [Set.indicator_of_mem ht, ← lintegral_indicator (measurable_flagUnitCube m),
      ← lintegral_const_mul' _ _ (show qrFlatDensity (flagLogsJoin m t) ≠ ⊤ from
        ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ flagUnitCube m
    · rw [Set.indicator_of_mem hu]
      have he (X : FlagShears m) :
          S.indicator (badFlagCountFin m (c*T)) (flagQRChart m (t,u,X)) =
          (flagCube m).indicator (fun Y => badFlagCountFin m (c*T) (flagQRChart m (t,u,Y))) X := by
        have h : flagQRChart m (t,u,X) ∈ S ↔ X ∈ flagCube m := by
          exact (flagReductionDomain_iff d T B D (t,u,X)).trans
            ⟨fun h => h.2.2, fun hx => ⟨ht,hu,hx⟩⟩
        by_cases hx : X ∈ flagCube m
        · rw [Set.indicator_of_mem (h.mpr hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (mt h.mp hx), Set.indicator_of_notMem hx]
      rw [lintegral_congr he, lintegral_indicator (flagCube_measurable m),
        flag_density_split m _ u]
      simp_rw [badFlagCountFin_chart]
      unfold badFlagCoordinateSlice
      simp only [mul_assoc, mul_comm]
      rfl
    · have hz (X : FlagShears m) :
          S.indicator (badFlagCountFin m (c*T)) (flagQRChart m (t,u,X)) = 0 :=
        Set.indicator_of_notMem (fun h => hu ((flagReductionDomain_iff d T B D (t,u,X)).mp h).2.1) _
      rw [Set.indicator_of_notMem hu,lintegral_congr hz,lintegral_zero,mul_zero]
  · have hz (u : FlagInternal m) (X : FlagShears m) :
        S.indicator (badFlagCountFin m (c*T)) (flagQRChart m (t,u,X)) = 0 :=
      Set.indicator_of_notMem (fun h => ht ((flagReductionDomain_iff d T B D (t,u,X)).mp h).1) _
    rw [Set.indicator_of_notMem ht]
    rw [lintegral_congr (fun u => (lintegral_congr (hz u)).trans lintegral_zero), lintegral_zero, mul_zero]

/-- §3, Galois sieve for the ordered coprime factorization pattern:
matrices admitting even one exceptional factorization. -/
theorem badPatternCount_upper (d : Fin (r+1) → ℕ) (b : Body) :
    let m := flagSizes d
    let n := ∑ i, m i
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ T : ℝ in atTop,
    (badPatternCount n m b T : ℝ) ≤
      C * T^(n^2-crossDegree m) * (log T)^r * exp (-a*sqrt (log T)) := by
  intro m n
  let c := 4 * (n : ℝ)^3
  have hn : 0 < n := (show 0 < m 0 from Nat.succ_pos _).trans_le
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,D,hB,hD,henc⟩ := bad_flag_encoding d
  obtain ⟨C,a,hC,ha,hupper⟩ := bad_flag_coordinate_upper d hc hB hD
  obtain ⟨Ω,_,_,hp,hf,hΩ,hav⟩ := integer_incidence_average n
  let v := matrixVolume (Fin n) (Fin n) Ω
  have hv : 0 < v.toReal := ENNReal.toReal_pos hp.ne' hf
  refine ⟨C / v.toReal,a,div_pos hC hv,ha,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),hupper] with T hT hu
  let S := qrUpper ⁻¹' flagReductionDomain d T B D
  have hs : MeasurableSet S := (flagReductionDomain_measurable _ _ _ _).preimage measurable_qrUpper
  have ht : 1 ≤ T := by linarith
  have h := hav (c := (badPatternCount n m b T : ℝ≥0∞)) hs
    (measurable_badFlagCountFin m (c*T)) (fun G hG =>
      bad_flag_pointwise (d := d) b G (henc hT (hΩ G hG).1 (hΩ G hG).2.1 (hΩ G hG).2.2))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (h.trans ((badFlagCountFin_integral d T B D c).le.trans hu))
  have ht' := log_nonneg ht
  have ht0 := zero_le_one.trans ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (le_div_iff₀ hv).mpr hr


theorem bad_pattern_rate (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) :
    BadPatternRate n k b := by
  cases r with
  | zero => omega
  | succ r =>
    let d := fun i => k i - 1
    have he : k = flagSizes d := funext fun i => (Nat.sub_add_cancel (hk i)).symm
    subst n
    rw [he]
    exact badPatternCount_upper d b

/-- The Galois conclusion of Theorem 2, both for arbitrary coprime
factorizations and for factorizations into irreducibles. -/
theorem product_galois_proportion (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (k : Fin r → ℕ)
    (hk : ∀ i, 1 ≤ k i) (hs : (∑ i, k i) = n) (b : Body) (irr : Bool) :
    Tendsto (fun T => (badPatternCount n k b T : ℝ) / patternCount n k b T irr)
      atTop (nhds 0) ∧
    Tendsto (fun T => (goodPatternCount n k b T irr : ℝ) / patternCount n k b T irr)
      atTop (nhds 1) :=
  (bad_pattern_rate n hr k hk hs b).proportions n hr k hk hs b irr

/-- Almost every reducible polynomial with no linear factor, counted with
its matrix multiplicity, has the full group for the quadratic split. -/
theorem quadratic_galois_proportion {n : ℕ} (hn : 4 ≤ n) (b : Body) :
    Tendsto (fun T => (goodPatternCount n ![2,n-2] b T true : ℝ) /
      ((reducibleCount n b T : ℝ) - eigenvalueCount n b T)) atTop (nhds 1) := by
  have hk : ∀ i, 1 ≤ ![2,n-2] i := by
    intro i
    fin_cases i <;> simp
    omega
  have hs : (∑ i, ![2,n-2] i) = n := by simp [Fin.sum_univ_two]; omega
  exact (bad_pattern_rate n (by decide : 1 ≤ 2) _ hk hs b).quadratic_proportion hn b

/-- Semantic content of the predicate used in the numerator: positive-degree
factors are irreducible and the actual splitting-field group is the product. -/
theorem full_product_of_good_pattern {k : Fin r → ℕ} (hk : ∀ i, 1 ≤ k i)
    {p : ℚ[X]} {irr : Bool} (h : HasPattern k p irr) (hb : ¬ HasBadPattern k p) :
    HasPattern k p true ∧
    Nonempty (Gal(p.SplittingField/ℚ) ≃* (∀ i, Equiv.Perm (Fin (k i)))) := by
  obtain ⟨f,hf,hc,he⟩ := h
  have hm : ∀ i, (f i).Monic ∧ (f i).natDegree = k i :=
    fun i => ⟨(hf i).1,(hf i).2.1⟩
  have hfull : RationalFullGalois k f := by
    by_contra hn
    exact hb ⟨f,hm,hc,he,hn⟩
  refine ⟨⟨f,fun i => ⟨(hm i).1,(hm i).2,fun _ => hfull.irreducible hm i (hk i)⟩,hc,he⟩,?_⟩
  rw [he]
  obtain ⟨_,e,_⟩ := hfull.mulEquiv hm
  exact ⟨e⟩

end
end Matrices
