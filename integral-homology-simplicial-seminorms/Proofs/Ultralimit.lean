module

public import Proofs.RealTransfer
public import Proofs.Mean
public import Proofs.Ordinary

@[expose] public section

namespace ZeroSeminorm.Digits

open Filter Bar Topology
open scoped Classical
noncomputable section

def value : (ℕ → ℝ) →ₗ[ℝ] ℝ := (limit_extension (Ultrafilter.of (atTop : Filter ℕ))).choose

theorem value_const (a : ℝ) : value (fun _ => a) = a :=
  (limit_extension _).choose_spec _ _ tendsto_const_nhds

theorem value_eventual {u v : ℕ → ℝ} (h : ∀ᶠ m in atTop, u m = v m) : value u = value v := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (limit_extension _).choose_spec
  apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
  exact tendsto_const_nhds.congr' (h.mono (fun _ he => (sub_eq_zero.mpr he).symm))

theorem value_bound {u : ℕ → ℝ} {M : ℝ} (h : ∀ m, ‖u m‖ ≤ M) : ‖value u‖ ≤ M := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hh : Metric.closedBall 0 M ∈ U.map u := by
    change ∀ᶠ m in (U : Filter ℕ), u m ∈ Metric.closedBall 0 M
    exact Eventually.of_forall (fun m => Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact h m))
  obtain ⟨x,hx,he⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall _ _) _ hh
  rw [Ultrafilter.coe_map] at he
  unfold value
  rw [(limit_extension U).choose_spec _ _ he]
  simpa [Metric.mem_closedBall] using hx

namespace Charts
variable {E K : Type} [Group E] [Group K] {j : E →* K} {n b : ℕ} (p : Charts j b)

def liftAlg (f : C E n →ₗ[ℝ] ℝ) : C K n →ₗ[ℝ] ℝ where
  toFun x := value (fun m => f (p.normalized n m x))
  map_add' x y := by
    simp only [map_add]
    exact map_add value _ _
  map_smul' r x := by
    simp only [map_smul]
    exact map_smul value _ _

theorem liftAlg_id (f : C E n →ₗ[ℝ] ℝ) (x : C E n) :
    p.liftAlg f (induced j n x) = f x :=
  (value_eventual ((p.normalized_id x).mono
    (fun _ h => congrArg f h))).trans (value_const _)

theorem liftAlg_bd (f : C E n →ₗ[ℝ] ℝ) (x : C K (n+1)) :
    p.liftAlg (f.comp (bd E n).toLinearMap) x = p.liftAlg f (bd K n x) :=
  value_eventual ((p.normalized_bd x).mono (fun _ h => congrArg f h.symm))

theorem liftAlg_bound (f : Co E n) (x : C K n) : ‖p.liftAlg f.toLinearMap x‖ ≤ ‖f‖ * ‖x‖ :=
  value_bound (fun m => (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (p.normalized_bound x m) (norm_nonneg _)))

def liftCo (f : Co E n) : Co K n :=
  (p.liftAlg f.toLinearMap).mkContinuous ‖f‖ (p.liftAlg_bound f)

theorem liftCo_bound (f : Co E n) : ‖p.liftCo f‖ ≤ ‖f‖ :=
  (p.liftCo f).opNorm_le_bound (norm_nonneg _) (p.liftAlg_bound f)

def liftLin (n : ℕ) : Co E n →ₗ[ℝ] Co K n where
  toFun := p.liftCo
  map_add' f g := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_add value (fun m => f (p.normalized _ m x)) (fun m => g (p.normalized _ m x))
  map_smul' r f := by
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul value r (fun m => f (p.normalized _ m x))

def liftMap : CochainMap E K where
  act n := (p.liftLin n).mkContinuous 1 (fun f => by rw [one_mul];exact p.liftCo_bound f)
  norm _ f := p.liftCo_bound f
  comm n f := ContinuousLinearMap.ext (fun x => p.liftAlg_bd f.toLinearMap x)

theorem retract (n : ℕ) : Function.LeftInverse ((pull j).lift n) (p.liftMap.lift n) := by
  apply CochainMap.retract
  intro f
  apply gen_ext
  intro t
  rw [pull_gen,← induced_gen]
  exact p.liftAlg_id f.toLinearMap _

theorem preserves (x : HBound E n) (h : Diagonal.ordinaryZero x) :
    Diagonal.ordinaryZero (p.liftMap.lift n x) := by
  obtain ⟨u,rfl,f,hf⟩ := h
  have he : f.comp (bd E n).toLinearMap = u.val.toLinearMap := LinearMap.ext hf
  refine ⟨p.liftMap.coc _ u,rfl,p.liftAlg f,fun t => ?_⟩
  rw [← p.liftAlg_bd,he]
  rfl

include p in
theorem boundedSection (n : ℕ) : Diagonal.hasSection j n := by
  refine ⟨p.liftMap.lift n,p.retract n,fun x => le_antisymm (p.liftMap.contraction _) ?_,p.preserves⟩
  have h := (pull j).contraction (p.liftMap.lift n x)
  rwa [p.retract n x] at h

end Charts

theorem compression (E : Type) [Group E] [Countable E] (h : commutator E = ⊤) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧
      (∀ R : Type, ∀ [CommRing R], ∀ n, homology_injective j R n) ∧
      (∀ n, ∀ x : C E n, cost (induced j n x) = cost x) ∧
      ∀ n, Diagonal.hasSection j n := by
  obtain ⟨K,gK,hK,j,hj,⟨p⟩,⟨q⟩⟩ := duplex E h
  exact ⟨K,gK,hK,j,hj,fun _ _ _ => coprime_injection p q,fun _ => cost_preserved p,p.boundedSection⟩

end
end ZeroSeminorm.Digits
