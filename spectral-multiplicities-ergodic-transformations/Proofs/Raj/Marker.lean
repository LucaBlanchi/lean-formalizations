module
public import Proofs.Raj.UniformPick

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace
open Word
open scoped Fin.NatCast
variable {ρ : Measure Torus} [IsProbabilityMeasure ρ]
variable {μ ν : Measure Shift} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {p : ℕ → ℕ} {i j : ℤ} {k : ℕ} {a : Shift → Fin k}

@[simp] lemma rot_add (u v : ℤ) (x : Shift) : rotate u (rotate v x) = rotate (v+u) x := by
  ext1 i;simp [rotate,add_assoc]

@[simp] lemma rot_zero (x : Shift) : rotate 0 x = x := by ext1 i;simp [rotate]

variable {mp : ∀ l, MeasurePreserving (rotate l) μ μ}

lemma escape_zero (hm : StrongMix μ mp) {S B : Set Shift}
    (hs : MeasurableSet S) (hb : MeasurableSet B) (hpos : 0 < μ.real B)
    (ht : ∀ x ∈ S, ∀ n : ℕ, rotate n x ∉ B) : μ.real S = 0 := by
  let f := indicatorConstLp 2 hs (measure_ne_top μ _) (1:ℂ)
  let g := indicatorConstLp 2 hb (measure_ne_top μ _) (1:ℂ)
  have he (n : ℕ) : inner ℂ f (Lp.compMeasurePreserving _ (mp n) g) = 0 := by
    unfold f
    rw [L2.inner_indicatorConstLp_one]
    have eq : Lp.compMeasurePreserving _ (mp n) g =ᵐ[μ]
        fun x => B.indicator (fun _ => (1:ℂ)) (rotate n x) :=
      (Lp.coeFn_compMeasurePreserving g (mp n)).trans
        ((mp n).quasiMeasurePreserving.ae indicatorConstLp_coeFn)
    rw [integral_congr_ae (ae_restrict_of_ae eq)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => Set.indicator_of_notMem (ht x hx n) _
  have t := (hm f g).comp (show Tendsto (fun n : ℕ => (n:ℤ)) atTop cofinite from
    (show Injective (fun n : ℕ => (n:ℤ)) from Nat.cast_injective).tendsto_cofinite.mono_left
      Nat.cofinite_eq_atTop.ge)
  simp only [Function.comp_def,he] at t
  have e := tendsto_nhds_unique t tendsto_const_nhds
  simpa [f,g,integral_indicatorConstLp,hpos.ne'] using e

lemma marker (h : Law ρ μ) (hd : Fades ρ) (hm : StrongMix μ (invariant h))
    (k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Shift → Fin k, (∀ i, MeasurableSet {x | a x = i}) ∧
      μ.real {x | a (rotate 1 x) ≠ a x + 1} ≤ ε := by
  let z := fun _ : Shift => (0:Fin 1)
  have hz : ∀ i, MeasurableSet {x | z x = i} := by intro i; simp [z,Subsingleton.elim (0:Fin 1) i]
  let σ := μ.map (pick z 1)
  have hp : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (pick_meas hz 1).aemeasurable).mpr inferInstance
  have hn : NullSingletonClass σ := pick_null h hd hz one_pos
  obtain ⟨t,ht⟩ := quantile σ (v:=min ε 1) ⟨(lt_min hε one_pos).le,min_le_right _ _⟩
  let B := pick z 1 ⁻¹' below t
  have me : MeasurableSet B := pick_meas hz _ (below_meas _)
  have mass : μ.real B = min ε 1 := by
    unfold σ at ht
    rw [Measure.real,Measure.map_apply (pick_meas hz _) (below_meas _)] at ht;exact ht
  let S := (⋃ n : ℕ, rotate n ⁻¹' B)ᶜ
  have ms : MeasurableSet S := (MeasurableSet.iUnion fun n : ℕ =>
    ((invariant h) n).measurable me).compl
  have inS (x : Shift) : x ∈ S ↔ ∀ n : ℕ, rotate n x ∉ B := by simp [S]
  have zero := escape_zero hm ms me (mass.symm ▸ lt_min hε one_pos)
    (fun x hx => (inS x).mp hx)
  let P (x : Shift) (n : ℕ) := rotate n x ∈ B ∨ x ∈ S
  have ex (x : Shift) : ∃ n, P x n := by
    by_cases hx : x ∈ S
    · exact ⟨0,.inr hx⟩
    rw [inS] at hx
    push Not at hx
    obtain ⟨n,hx⟩ := hx
    exact ⟨n,.inl hx⟩
  let d (x : Shift) := Nat.find (ex x)
  have md : Measurable d := measurable_find ex
    (fun n => (((invariant h) n).measurable me).union ms)
  refine ⟨fun x => -(d x : Fin k),fun i =>
    md (Set.to_countable {n : ℕ | -(n:Fin k) = i} |>.measurableSet),?_⟩
  apply le_trans (measureReal_mono (μ:=μ) (s₂:=B ∪ S) _)
  · exact (measureReal_union_le _ _).trans (by rw [mass,zero,add_zero];exact min_le_left _ _)
  intro x hx
  by_contra e
  have nb : x ∉ B := fun h => e (.inl h)
  have ns : x ∉ S := fun h => e (.inr h)
  have p := (Nat.find_spec (ex x)).resolve_right ns
  change rotate (d x) x ∈ B at p
  have nd : d x ≠ 0 := by intro eq; rw [eq] at p;simp [nb] at p
  have Q (m : ℕ) : rotate m (rotate 1 x) = rotate ((m+1:ℕ):ℤ) x := by
    simp [add_comm]
  have y : rotate (d x - 1 : ℕ) (rotate 1 x) ∈ B := by
    rw [Q,Nat.sub_add_cancel (by omega)]; exact p
  have lo : d (rotate 1 x) ≤ d x - 1 := Nat.find_min' (ex _) (Or.inl y)
  have ny : rotate 1 x ∉ S := fun hy => (inS _).mp hy _ y
  have hi := (Nat.find_spec (ex (rotate 1 x))).resolve_right ny
  rw [Q] at hi
  have u : d x ≤ d (rotate 1 x) + 1 := Nat.find_min' (ex _) (Or.inl hi)
  apply hx
  dsimp only
  rw [show d x = d (rotate 1 x) + 1 from by omega,Nat.cast_add,Nat.cast_one]
  abel

end SpectralMultiplicity.Raj
