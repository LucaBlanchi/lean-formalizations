module

public import Proofs.FixedPartition
public import Proofs.WalshChain

/-! Two copies of a matrix element. Alternating the grouping permits a smaller loss. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Partition
open Finset
open scoped Classical
variable {A B W T V : Type} [Fintype W] [Fintype T] [Fintype V] {q r s : ℕ}

theorem tensor_dot (u v : W → ℝ) (a b : T → ℝ) :
    inner (tensor u a) (tensor v b) = inner u v * inner a b := by
  unfold inner tensor
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem attach {u : Cube A → W → ℝ} (h : Run A W q u) (b : T → ℝ) (hb : inner b b = 1) :
    Run A (W × T) q (fun x => tensor (u x) b) := by
  induction h with
  | start v hv => exact .start _ (by rw [tensor_norm,hv,hb,one_mul])
  | free _ U ih => simpa only [columns_tensor] using ih.free (U.columns T)
  | query _ p ih =>
    convert ih.query (fun i => p i.1) using 1
    funext x i
    simp [tensor,mul_assoc]

def flipGate (W : Type) [Fintype W] : Gate (W × W) where
  act :=
    { toFun := fun u => u ∘ Prod.swap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  preserve u v := (Equiv.prodComm W W).sum_comp (fun i => u i * v i)

variable [AddCommGroup V]

theorem pull (L : Form V) (f : B → A) (c : Fin q → V → B) (x : Cube A) :
      chain L q (fun i j => f (c i j)) x = chain L q c (x ∘ f) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [chain,chain,ih (fun k => c k.succ)];rfl

theorem chain_adaptive (L : Form V) :
    standard ((Fin q × V) ⊕ (Fin q × V)) q (twoCopies (chainValue L q)) := by
  rw [standard_iff]
  let a := fun (i : Fin q) (j : V) => Sum.inl (β:=Fin q × V) (i,j)
  let b := fun (i : Fin q) (j : V) => Sum.inr (α:=Fin q × V) (i,j)
  have hu := attach (chain_run (q:=q) L a) _ (unit_norm (0:V))
  have hv := (attach (chain_run (q:=q) L b) _ (unit_norm (0:V))).free (flipGate V)
  refine Mix.pure ⟨_,inferInstance,_,_,hu,hv,?_⟩
  funext x
  have flip (u v : V → ℝ) : (flipGate V).act (tensor u v) = tensor v u := by
    funext i
    exact mul_comm _ _
  rw [flip,tensor_dot,inner_comm _ (unitAt _),inner_unit,inner_unit]
  unfold twoCopies chainValue
  rw [← pull L Sum.inl Prod.mk,← pull L Sum.inr Prod.mk]

theorem move_queries {u v : Cube A → W → ℝ}
    (hu : Run A W r u) (hv : Run A W (s+q) v) :
    ∃ a b, Run A W (r+q) a ∧ Run A W s b ∧
      ∀ x, inner (u x) (v x) = inner (a x) (b x) := by
  induction q generalizing r u v with
  | zero => exact ⟨_,_,hu,hv,fun _ => rfl⟩
  | succ q ih =>
    obtain ⟨w,p,U,hw,he⟩ := hv.last rfl
    obtain ⟨a,b,ha,hb,h⟩ := ih ((hu.free U.reverse).query p) hw
    rw [show r+(q+1) = r+1+q by omega]
    refine ⟨a,b,ha,hb,fun x => ?_⟩
    rw [← h,he,← U.rev_inner]
    exact sum_congr rfl fun i _ => by dsimp only;ring

theorem half_chain (L : Form V) (k : ℕ) :
    parallel (Fin (k+1+(k+1)) × V) (k+1)
      (fun x => chainValue L (k+1+(k+1)) x / Real.sqrt (Fintype.card V)^k) := by
  have h := chain_run (q:=k+1+(k+1)) L Prod.mk
  obtain ⟨a,b,ha,hb,he⟩ := move_queries (s:=k+1) (q:=k+1)
    (.start _ (unit_norm (0:V))) h
  rw [zero_add] at ha
  have ht := fold_pair ha hb
  simp only [← he,inner_unit] at ht
  exact ht

theorem batch_lift (f : A → B) {u : Cube A → W → ℝ} (h : Batch A W q u) :
    Batch B W q (fun x => u (x ∘ f)) := by
  obtain ⟨v,p,U,hv,he⟩ := h
  refine ⟨v,fun i j => (p i j).map f,U,hv,fun x => ?_⟩
  dsimp only
  rw [he]
  have e (i : Option A) : address x (i.map f) = address (x ∘ f) i := by cases i <;> rfl
  simp [phase,e]

theorem product_parallel {p t : Signal A} (h : parallel A q p) (h' : parallel A r t) :
    parallel (A ⊕ A) (q+r) (fun x => p (x ∘ Sum.inl) * t (x ∘ Sum.inr)) := by
  induction h with
  | average a ha hs p _ ih =>
    simpa only [parallel,sum_mul,mul_assoc] using Mix.average a ha hs _ ih
  | pure h =>
    induction h' with
    | average a ha hs p _ ih =>
      simpa only [parallel,mul_sum,mul_left_comm] using Mix.average a ha hs _ ih
    | pure h' =>
      obtain ⟨W,inst,u,v,hu,hv,rfl⟩ := h
      obtain ⟨T,inst',a,b,ha,hb,rfl⟩ := h'
      exact Mix.pure ⟨W × T,inferInstance,_,_,(batch_lift Sum.inl hu).tensor (batch_lift Sum.inr ha),
        (batch_lift Sum.inl hv).tensor (batch_lift Sum.inr hb),funext fun _ => (tensor_dot _ _ _ _).symm⟩

theorem chain_parallel (L : Form V) (k : ℕ) :
    oneBatch ((Fin (k+1+(k+1)) × V) ⊕ (Fin (k+1+(k+1)) × V)) (k+1+(k+1))
      (fun x => twoCopies (chainValue L (k+1+(k+1))) x / (Fintype.card V : ℝ)^k) := by
  rw [oneBatch_iff]
  simpa only [div_mul_div_comm,← mul_pow,Real.mul_self_sqrt (Nat.cast_nonneg _),twoCopies]
    using product_parallel (half_chain L k) (half_chain L k)

end WeakQueries.Partition
