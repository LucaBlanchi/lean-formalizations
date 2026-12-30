module

public import Proofs.Realification

/-! Compile each routed call into the same phase oracle on the bare register. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open scoped Classical
variable {A W T B : Type} [Fintype W] [Fintype A] [Fintype T] [Fintype B] {q D : ℕ}

theorem routed_embedding (p : W → Option A) (hr : routed p) :
    ∃ f : W ↪ Bool × A, ∀ i, fixedAddress (f i) = p i := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hr.2
  let f (i : W) : Bool × A := if h : p i = none then (false,j ⟨i,h⟩)
    else (true,(p i).get (Option.ne_none_iff_isSome.mp h))
  have he (i : W) : fixedAddress (f i) = p i := by
    unfold f
    split
    · exact Eq.symm (by assumption)
    · exact Option.some_get _
  refine ⟨⟨f,?_⟩,he⟩
  intro i k h
  have hp := (he i).symm.trans ((congrArg fixedAddress h).trans (he k))
  cases hi : p i with
  | none =>
    have hk := hp.symm.trans hi
    simp only [f,dite_eq_left hi,dite_eq_left hk,Prod.mk.injEq] at h
    exact congrArg Subtype.val (j.injective h.2)
  | some a => exact hr.1 i k a hi (hp.symm.trans hi)

theorem padded_equiv (f : W ↪ B) (hc : Fintype.card W + Fintype.card T = Fintype.card B) :
    ∃ e : W ⊕ T ≃ B, ∀ i, e (.inl i) = f i := by
  let a := Equiv.ofInjective f f.injective
  let b : T ≃ ↥((Set.range f)ᶜ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_compl_set,← Fintype.card_congr a,← hc,Nat.add_sub_cancel_left])
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.Set.sumCompl _),fun _ => rfl⟩

def routeGate (e : B ≃ B) : Gate B where
  act :=
    { toFun := fun u => u ∘ e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  preserve u v := e.sum_comp fun i => u i * v i

def paddedState (e : W ⊕ T ≃ B) (u : W → ℝ) : B → ℝ := stack u 0 ∘ e.symm

theorem padded_inner (e : W ⊕ T ≃ B) (u v : W → ℝ) :
    inner (paddedState e u) (paddedState e v) = inner u v := by
  refine (e.symm.sum_comp (fun i => stack u (0 : T → ℝ) i * stack v 0 i)).trans ?_
  change inner (stack _ _) (stack _ _) = _
  rw [stack_inner]
  simp [inner]

def paddedGate (e : W ⊕ T ≃ B) (U : Gate W) : Gate B :=
  (stackGate U (Gate.id T)).change e

theorem padded_act (e : W ⊕ T ≃ B) (U : Gate W) (u : W → ℝ) :
    (paddedGate e U).act (paddedState e u) = paddedState e (U.act u) := by
  have h : paddedState e u ∘ e = stack u 0 := by simp [paddedState,Function.comp_def]
  funext i
  change (stackGate U (Gate.id T)).act (paddedState e u ∘ e) (e.symm i) = _
  rw [h,stack_act]
  rfl

theorem padded_twice (e : W ⊕ T ≃ B) (U : Gate W) (h : ∀ u, U.act (U.act u) = u)
    (u : B → ℝ) : (paddedGate e U).act ((paddedGate e U).act u) = u := by
  let G := stackGate U (Gate.id T)
  have he : (paddedGate e U).act u ∘ e = G.act (u ∘ e) := by
    funext i
    change G.act (u ∘ e) (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  funext i
  change G.act ((paddedGate e U).act u ∘ e) (e.symm i) = _
  rw [he,stack_twice U (Gate.id T) h (fun _ => rfl)]
  simp

omit [Fintype A] in
theorem compile_query {v : Cube A → W → ℝ} (p : W → Option A) (label : B → Option A)
    (a : W ↪ B) (ha : ∀ i, label (a i) = p i)
    (e : W ⊕ T ≃ B)
    (ih : ∀ f : W ⊕ T ≃ B, ComplexRun A B (· = label) q
      (fun x => extendState (paddedState f (v x)))) :
    ComplexRun A B (· = label) (q+1)
      (fun x => extendState (paddedState e (fun i => address x (p i)*v x i))) := by
  obtain ⟨f,hf⟩ := padded_equiv a (by rw [← Fintype.card_sum];exact Fintype.card_congr e :
    Fintype.card W + Fintype.card T = Fintype.card B)
  let g := routeGate (e.symm.trans f)
  let w (x : Cube A) := fun i => address x (p i) * v x i
  have step (x : Cube A) :
      (fun i => (address x (label i) : ℂ) * extendState (paddedState f (v x)) i) =
        extendState (paddedState f (w x)) := by
    funext i
    obtain ⟨k,rfl⟩ := f.surjective i
    cases k with
    | inl j =>
      have hj : label (f (.inl j)) = p j := by rw [hf,ha]
      simp [hj,extendState,paddedState,stack,w]
    | inr j => simp [extendState,paddedState,stack]
  have route (u : W → ℝ) : g.act (paddedState f u) = paddedState e u := by
    funext i
    change stack u (0 : T → ℝ) (f.symm (f (e.symm i))) = _
    rw [f.symm_apply_apply]
    rfl
  simpa only [step,Gate.complex_act,route] using
    ((ih f).query label rfl).free g.complexify

theorem Register.compile {v : Cube A → W → ℝ} (h : Register A W q v)
    (e : W ⊕ T ≃ Bool × A) :
    ComplexRun A (Bool × A) (· = fixedAddress) q
      (fun x => extendState (paddedState e (v x))) := by
  induction h generalizing e with
  | start v hv => exact .start _ (by rwa [extend_overlap,padded_inner])
  | free _ U ih =>
    simpa only [Gate.complex_act,padded_act] using (ih e).free (paddedGate e U).complexify
  | @query q v _ p hr ih =>
    obtain ⟨a,ha⟩ := routed_embedding p hr
    exact compile_query p fixedAddress a ha e ih

theorem pure_compile (A : Type) [Fintype A] : pureRegister A ≤ complexRegister A := by
  rintro q _ ⟨W,inst,u,M,hw,hu,hm,rfl⟩
  let T := Fin (2*Fintype.card A - Fintype.card W)
  let e : W ⊕ T ≃ Bool × A := Fintype.equivOfCardEq (by
    simp [Fintype.card_sum,T,Fintype.card_prod,Nat.add_sub_of_le hw])
  refine ⟨_,(paddedGate e M).complexify,hu.compile e,
    Gate.complex_involution _ (padded_twice e M hm),?_⟩
  funext x
  simp only [Gate.complex_act,padded_act,extend_overlap,padded_inner]

theorem pure_relax (h : 2*Fintype.card A ≤ D) : complexRegister A ≤ complexDimension D A := by
  rintro q _ ⟨u,M,hu,hm,rfl⟩
  refine .pure ⟨Bool × A,inferInstance,by simpa using h,u,M,?_,hm,rfl⟩
  induction hu with
  | start v hv => exact .start v hv
  | free _ U ih => exact ih.free U
  | query _ p _ ih => exact ih.query p trivial

end WeakQueries
