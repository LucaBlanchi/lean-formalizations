module

public import Proofs.ComplexModels

/-! Exact transport of normalized states, unitary gates, and final reflections. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
variable {A W : Type} [Fintype W] {q D : ℕ}

def splitState (u : W → ℂ) : Bool × W → ℝ :=
  fun i => if i.1 then (u i.2).re else (u i.2).im

def joinState (u : Bool × W → ℝ) : W → ℂ := fun i => ⟨u (true,i),u (false,i)⟩

omit [Fintype W] in
@[simp] theorem join_split (u : W → ℂ) : joinState (splitState u) = u := rfl

omit [Fintype W] in
@[simp] theorem split_join (u : Bool × W → ℝ) : splitState (joinState u) = u := by
  funext ⟨b,i⟩
  cases b <;> rfl

theorem split_inner (u v : W → ℂ) : inner (splitState u) (splitState v) = overlap u v := by
  simp [inner,splitState,Fintype.sum_prod_type,overlap,sum_add_distrib]

omit [Fintype W] in
theorem split_mul (a : W → ℝ) (u : W → ℂ) :
    splitState (fun i => (a i : ℂ)*u i) = fun i => a i.2 * splitState u i := by
  funext ⟨b,i⟩
  cases b <;> simp [splitState]

def UnitaryGate.realify (U : UnitaryGate W) : Gate (Bool × W) where
  act :=
    { toFun := fun u => splitState (U.act (joinState u))
      map_add' := by
        intro u v
        have h : joinState (u+v) = joinState u + joinState v := rfl
        rw [h,map_add]
        funext ⟨b,i⟩
        cases b <;> rfl
      map_smul' := by
        intro c u
        have h : joinState (c • u) = (c:ℂ) • joinState u := by
          funext i; apply Complex.ext <;> simp [joinState]
        rw [h,map_smul]
        funext ⟨b,i⟩
        cases b <;> simp [splitState] }
  preserve u v := by
    change inner (splitState _) (splitState _) = _
    rw [split_inner,U.preserve,← split_inner,split_join,split_join]

theorem UnitaryGate.real_involution (U : UnitaryGate W) (h : ∀ u, U.act (U.act u) = u)
    (u : Bool × W → ℝ) : U.realify.act (U.realify.act u) = u := by
  change splitState (U.act (U.act (joinState u))) = u
  rw [h,split_join]

theorem ComplexRun.realify {v : Cube A → W → ℂ} {a : (W → Option A) → Prop}
    (h : ComplexRun A W a q v) : Run A (Bool × W) q (fun x => splitState (v x)) := by
  induction h with
  | start v hv => exact .start _ (by rwa [split_inner])
  | free _ U ih => exact ih.free U.realify
  | query _ p _ ih =>
    simpa only [split_mul] using ih.query (fun i => p i.2)

theorem complexBatch.realify {v : Cube A → W → ℂ} (h : complexBatch A W q v) :
    Batch A (Bool × W) q (fun x => splitState (v x)) := by
  obtain ⟨u,p,U,hu,hv⟩ := h
  refine ⟨splitState u,fun i => p i.2,U.realify,by rwa [split_inner],fun x => ?_⟩
  dsimp only
  rw [hv]
  change U.realify.act (splitState (fun i => (phase (p i) x : ℂ) * u i)) = _
  rw [split_mul]

def extendState (u : W → ℝ) : W → ℂ := fun i => u i

theorem extend_overlap (u v : W → ℝ) : overlap (extendState u) (extendState v) = inner u v := by
  simp [overlap,inner,extendState]

def Gate.complexify (U : Gate W) : UnitaryGate W where
  act :=
    { toFun := fun u i => ⟨U.act (fun j => (u j).re) i,U.act (fun j => (u j).im) i⟩
      map_add' := by
        intro u v
        have e (f : ℂ → ℝ) (h : ∀ a b, f (a+b) = f a + f b) :
            (fun j => f ((u+v) j)) = (fun j => f (u j)) + fun j => f (v j) :=
          funext fun _ => h _ _
        simp only [e Complex.re Complex.add_re,e Complex.im Complex.add_im,map_add]
        rfl
      map_smul' := by
        intro c u
        have r : (fun j => ((c • u) j).re) =
            c.re • (fun j => (u j).re) - c.im • (fun j => (u j).im) := by funext j; simp
        have i : (fun j => ((c • u) j).im) =
            c.re • (fun j => (u j).im) + c.im • (fun j => (u j).re) := by funext j; simp
        simp only [r,i,map_add,map_sub,map_smul]
        funext j; apply Complex.ext <;> simp }
  preserve u v := by
    let a (z : W → ℂ) := fun j => (z j).re
    let b (z : W → ℂ) := fun j => (z j).im
    unfold overlap
    rw [sum_add_distrib,sum_add_distrib]
    exact congrArg₂ (· + ·) (U.preserve (a u) (a v)) (U.preserve (b u) (b v))

theorem Gate.complex_involution (U : Gate W) (h : ∀ u, U.act (U.act u) = u)
    (u : W → ℂ) : U.complexify.act (U.complexify.act u) = u := by
  funext i; apply Complex.ext <;> simp [complexify,h]

theorem Gate.complex_act (U : Gate W) (u : W → ℝ) :
    U.complexify.act (extendState u) = extendState (U.act u) := by
  funext i; apply Complex.ext <;> simp [complexify,extendState,← Pi.zero_def]

theorem Run.complexify {v : Cube A → W → ℝ} (h : Run A W q v) :
    ComplexRun A W (fun _ => True) q (fun x => extendState (v x)) := by
  induction h with
  | start v hv => exact .start _ (by rwa [extend_overlap])
  | free _ U ih => simpa only [Gate.complex_act] using ih.free U.complexify
  | query _ p ih =>
    convert ih.query p trivial using 1
    funext x i
    simp [extendState]

theorem Batch.complexify {v : Cube A → W → ℝ} (h : Batch A W q v) :
    complexBatch A W q (fun x => extendState (v x)) := by
  obtain ⟨u,p,U,hu,hv⟩ := h
  refine ⟨extendState u,p,U.complexify,by rwa [extend_overlap],fun x => ?_⟩
  dsimp only
  rw [hv,← Gate.complex_act]
  apply congrArg U.complexify.act
  funext i
  simp [extendState]

theorem measured_real {v : Cube A → W → ℂ} (M : UnitaryGate W) (x : Cube A) :
    overlap (v x) (M.act (v x)) =
      inner (splitState (v x)) (M.realify.act (splitState (v x))) := (split_inner _ _).symm

theorem measured_complex {v : Cube A → W → ℝ} (M : Gate W) (x : Cube A) :
    inner (v x) (M.act (v x)) =
      overlap (extendState (v x)) (M.complexify.act (extendState (v x))) := by
  rw [M.complex_act,extend_overlap]

theorem standard_transport (A : Type) : complexStandard A = standard A := by
  apply le_antisymm
  · intro q p h
    refine Mix.map h ?_
    rintro _ ⟨W,inst,u,M,hu,hm,rfl⟩
    exact .pure ⟨_,inferInstance,_,M.realify,hu.realify,M.real_involution hm,
      funext (measured_real (v:=u) M)⟩
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨W,inst,u,M,hu,hm,rfl⟩
  exact .pure ⟨W,inst,_,M.complexify,hu.complexify,M.complex_involution hm,
    funext (measured_complex (v:=u) M)⟩

theorem parallel_transport (A : Type) : complexParallel A = oneBatch A := by
  apply le_antisymm
  · intro q p h
    refine Mix.map h ?_
    rintro _ ⟨W,inst,u,M,hu,hm,rfl⟩
    exact .pure ⟨_,inferInstance,_,M.realify,hu.realify,M.real_involution hm,
      funext (measured_real (v:=u) M)⟩
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨W,inst,u,M,hu,hm,rfl⟩
  exact .pure ⟨W,inst,_,M.complexify,hu.complexify,M.complex_involution hm,
    funext (measured_complex (v:=u) M)⟩

theorem dimension_real (D : ℕ) (A : Type) : complexDimension D A ≤ dimension (2*D) A := by
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨W,inst,hw,u,M,hu,hm,rfl⟩
  exact .pure ⟨Bool × W,inferInstance,_,M.realify,by simp [Fintype.card_prod,hw],
    hu.realify,M.real_involution hm,funext (measured_real (v:=u) M)⟩

theorem dimension_complex (D : ℕ) (A : Type) : dimension D A ≤ complexDimension D A := by
  intro q p h
  refine Mix.map h ?_
  rintro _ ⟨W,inst,u,M,hw,hu,hm,rfl⟩
  exact .pure ⟨W,inst,hw,_,M.complexify,hu.complexify,M.complex_involution hm,
    funext (measured_complex (v:=u) M)⟩

end WeakQueries
