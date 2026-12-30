module

public import Proofs.ComplexLimits

/-! Literal address and answer layouts, with ancillary dimensions counted at query times. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open scoped Classical

section Physical
variable {A T : Type}

/-- One fixed oracle, tensored with the identity on the work register. -/
def layoutAddress (i : T × Bool × A) := fixedAddress i.2

def layoutPure (D : ℕ) (A : Type) [Fintype A] : Model A :=
  fun q p => ∃ (T : Type) (_ : Fintype T), Fintype.card (T × Bool × A) ≤ D ∧
    observed (ComplexRun A (T × Bool × A) (· = layoutAddress)) q p

def layoutAdaptive (A : Type) [Fintype A] : Model A :=
  Mix fun q p => ∃ D, layoutPure D A q p

/-- All q answer-address pairs are present simultaneously. -/
abbrev BatchSpace (T A : Type) (q : ℕ) := T × (Fin q → Bool × A)

def layoutParallel (A : Type) [Fintype A] : Model A :=
  Mix fun q p => ∃ (T : Type) (_ : Fintype T),
    observed (W:=BatchSpace T A q) (fun _ v =>
      ∃ (u : BatchSpace T A q → ℂ) (U : UnitaryGate (BatchSpace T A q)),
      overlap u u = 1 ∧ ∀ x, v x = U.act (fun i =>
        (phase (fun j => fixedAddress (i.2 j)) x : ℂ) * u i)) q p

end Physical

variable {A W T : Type} [Fintype A] [Fintype W] [Fintype T] {q D : ℕ}

theorem layout_relax (D : ℕ) (A : Type) [Fintype A] :
    Mix (layoutPure D A) ≤ complexDimension D A := by
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨T,inst,ht,u,M,hu,hm,rfl⟩
  refine .pure ⟨T × Bool × A,inferInstance,ht,u,M,?_,hm,rfl⟩
  clear h
  induction hu with
  | start v hv => exact .start v hv
  | free _ U ih => exact ih.free U
  | query _ p _ ih => exact ih.query p trivial

theorem Register.unitLayout {v : Cube A → W → ℝ} (h : Register A W q v)
    (e : W ⊕ T ≃ Unit × Bool × A) :
    ComplexRun A (Unit × Bool × A) (· = layoutAddress) q
      (fun x => extendState (paddedState e (v x))) := by
  induction h generalizing e with
  | start v hv => exact .start _ (by rwa [extend_overlap,padded_inner])
  | free _ U ih =>
    simpa only [Gate.complex_act,padded_act] using (ih e).free (paddedGate e U).complexify
  | query _ p hr ih =>
    obtain ⟨a,ha⟩ := routed_embedding p hr
    exact compile_query p layoutAddress ⟨fun i => ((),a i),fun _ _ h =>
      a.injective (congrArg Prod.snd h)⟩ ha e ih

theorem layout_lower (hD : 2*Fintype.card A ≤ D) : pureRegister A ≤ layoutPure D A := by
  rintro q _ ⟨W,inst,u,M,hw,hu,hm,rfl⟩
  let T := Fin (2*Fintype.card A - Fintype.card W)
  let e : W ⊕ T ≃ Unit × Bool × A := Fintype.equivOfCardEq (by
    simp [Fintype.card_sum,T,Fintype.card_prod,Nat.add_sub_of_le hw])
  refine ⟨Unit,inferInstance,by simpa using hD,_,(paddedGate e M).complexify,hu.unitLayout e,
    Gate.complex_involution _ (padded_twice e M hm),?_⟩
  funext x
  simp only [Gate.complex_act,padded_act,extend_overlap,padded_inner]

variable [Nonempty A]

def encodeAddress (p : Option A) : Bool × A :=
  match p with
  | none => (false,Classical.arbitrary A)
  | some i => (true,i)

omit [Fintype A] in
theorem decode_address (p : Option A) : fixedAddress (encodeAddress p) = p := by
  cases p <;> rfl

theorem Run.layout {v : Cube A → W → ℝ} (h : Run A W q v)
    (e : W ⊕ T ≃ W × Bool × A) :
    ComplexRun A (W × Bool × A) (· = layoutAddress) q
      (fun x => extendState (paddedState e (v x))) := by
  induction h generalizing e with
  | start v hv => exact .start _ (by rwa [extend_overlap,padded_inner])
  | free _ U ih =>
    simpa only [Gate.complex_act,padded_act] using (ih e).free (paddedGate e U).complexify
  | query _ p ih =>
    exact compile_query p layoutAddress ⟨fun i => (i,encodeAddress (p i)),fun _ _ h =>
      congrArg Prod.fst h⟩ (fun _ => decode_address _) e ih

theorem layout_standard (A : Type) [Fintype A] [Nonempty A] :
    layoutAdaptive A = standard A := by
  apply le_antisymm
  · intro q p h
    refine Mix.map h ?_
    rintro _ ⟨_,T,inst,_,u,M,hu,hm,rfl⟩
    exact .pure ⟨_,inferInstance,_,M.realify,hu.realify,M.real_involution hm,
      funext (measured_real (v:=u) M)⟩
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨W,inst,u,M,hu,hm,rfl⟩
  let D := Fintype.card (W × Bool × A)
  have hw : Fintype.card W ≤ D := Fintype.card_le_of_injective
    (fun i : W => (i,encodeAddress (A:=A) none)) (fun _ _ h => congrArg Prod.fst h)
  let T := Fin (D - Fintype.card W)
  let e : W ⊕ T ≃ W × Bool × A := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Nat.add_sub_of_le hw])
  refine .pure ⟨D,W,inst,le_rfl,_,(paddedGate e M).complexify,hu.layout e,
    Gate.complex_involution _ (padded_twice e M hm),?_⟩
  funext x
  simp only [Gate.complex_act,padded_act,extend_overlap,padded_inner]

theorem layout_batch (A : Type) [Fintype A] [Nonempty A] :
    layoutParallel A = oneBatch A := by
  apply le_antisymm
  · rw [← parallel_transport]
    intro q p h
    refine Mix.map h ?_
    rintro _ ⟨T,inst,u,M,⟨a,U,ha,he⟩,hm,rfl⟩
    exact .pure ⟨BatchSpace T A q,inferInstance,u,M,
      ⟨a,fun i j => fixedAddress (i.2 j),U,ha,he⟩,hm,rfl⟩
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨W,inst,u,M,⟨a,p,U,ha,he⟩,hm,rfl⟩
  let f : W ↪ BatchSpace W A q :=
    ⟨fun i => (i,fun j => encodeAddress (p i j)),fun _ _ h => congrArg Prod.fst h⟩
  let T := Fin (Fintype.card (BatchSpace W A q) - Fintype.card W)
  obtain ⟨e,hef⟩ := padded_equiv (T:=T) f (by
    rw [Fintype.card_fin,Nat.add_sub_of_le (Fintype.card_le_of_embedding f)])
  refine .pure ⟨W,inst,fun x => extendState (paddedState e (u x)),(paddedGate e M).complexify,
    ⟨extendState (paddedState e a),(paddedGate e U).complexify,
      by rwa [extend_overlap,padded_inner],?_⟩,
    Gate.complex_involution _ (padded_twice e M hm),?_⟩
  · intro x
    dsimp only
    rw [he,← padded_act,← Gate.complex_act]
    apply congrArg (paddedGate e U).complexify.act
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    cases k with
    | inl j =>
      have hj (l : Fin q) : fixedAddress ((e (.inl j)).2 l) = p j l := by
        rw [hef];exact decode_address _
      simp [hj,extendState,paddedState,stack]
    | inr j => simp [extendState,paddedState,stack]
  · funext x
    simp only [Gate.complex_act,padded_act,extend_overlap,padded_inner]

open Filter Topology Real

theorem layout_interval_limit {D : ℕ → ℕ} (hD : ∀ᶠ n in atTop, 2*n ≤ D n)
    (hl : Tendsto (fun n => logb 2 (D n)/logb 2 n) atTop (𝓝 1))
    (M : ∀ n : ℕ, Model (Fin n)) (lower : ∀ᶠ n in atTop, layoutPure (D n) (Fin n) ≤ M n)
    (upper : ∀ᶠ n in atTop, M n ≤ Mix (layoutPure (D n) (Fin n))) :
    Tendsto (fun n : ℕ => comparison (M n)/logb 2 n) atTop (𝓝 (1/2)) := by
  refine space_limit (D:=fun n => 2*D n) (hD.mono fun n h => by omega)
    (doubled_log hD hl) M ?_ ?_
  · filter_upwards [hD,lower] with n hn h
    exact (layout_lower (by rwa [Fintype.card_fin])).trans h
  · exact upper.mono fun n h => (h.trans (layout_relax _ _)).trans (dimension_real _ _)

end WeakQueries
