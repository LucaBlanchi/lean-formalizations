module

public import Proofs.Signed
public import Proofs.Star

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Chain Finset
open scoped Classical
noncomputable section

variable {E : Type} [Group E] {n : ℕ}

def signedAction (E : Type) [Group E] : Bar.Averager E where
  act := rawAlt E
  comm n x := by
    have h : (Raw.bd E n).comp (rawAlt E (n+1)) = (rawAlt E n).comp (Raw.bd E n) := by
      apply Chain.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,rawAlt_basis,signed_bd,Raw.bd_basis,map_sum,map_smul]
      rfl
    exact DFunLike.congr_fun h x
  vertex x := by
    have hh (σ : P 1) : σ = 1 := Subsingleton.elim _ _
    refine ⟨x,?_⟩
    rw [rawAlt_basis,signed,Finset.sum_eq_single (1 : P 1)]
    · simp [parity]
    · exact fun σ _ hn => (hn (hh σ)).elim
    · simp
  equivariant a n x := by
    have h : (rawAlt E n).comp (Raw.push (a * ·) n) =
        (Raw.push (a * ·) n).comp (rawAlt E n) := by
      apply Chain.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply,Raw.push_basis,rawAlt_basis,signed,map_smul,map_sum]
      rfl
    exact DFunLike.congr_fun h x

theorem signed_action (x : Fin (n+1) → E) :
    (signedAction E).alt n (Bar.gen x) = Bar.proj E n (signed x) := by
  rw [← Bar.proj_basis,(signedAction E).alt_proj]
  exact congrArg (Bar.proj E n) (rawAlt_basis _)

theorem signed_bound (x : Fin (n+1) → E) :
    ‖(signedAction E).alt n (Bar.gen x)‖ ≤ 1 := by
  have hh : ∀ a, ‖(Bar.proj E n).toLinearMap (basis a)‖ ≤ 1 :=
    fun a => by simp
  rw [signed_action]
  exact (Chain.bound hh (signed x)).trans (by rw [one_mul]; exact norm_signed _)

def eval (f : Bar.Co E n) : C E (n+1) := fun x => f (Bar.gen x)

def antisym (f : Bar.Co E n) : C E (n+1) := eval (f.comp ((signedAction E).alt n))

theorem alt_antisym (f : Bar.Co E n) : alt (antisym f) := by
  intro t σ
  simp only [antisym,eval,ContinuousLinearMap.comp_apply,signed_action,signed_perm,map_smul,smul_eq_mul]

theorem inv_antisym (f : Bar.Co E n) : invariant (antisym f) :=
  fun a t => by simp only [antisym,eval,Bar.gen_inv]

theorem bound_antisym (f : Bar.Co E n) : supBound (antisym f) ‖f‖ := by
  refine ⟨norm_nonneg _,fun t => ?_⟩
  exact (f.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (signed_bound t)
    (norm_nonneg _)).trans (le_of_eq (mul_one _)))

theorem eval_comp (f : Bar.Co E n) : eval (f.comp (Bar.bd E n)) = d (eval f) := by
  funext t
  simp only [eval,ContinuousLinearMap.comp_apply,Bar.bd_gen,map_sum,map_smul,smul_eq_mul]
  rfl

theorem antisym_comp (f : Bar.Co E n) : antisym (f.comp (Bar.bd E n)) = d (antisym f) := by
  unfold antisym
  rw [← eval_comp]
  funext x
  simp only [eval,ContinuousLinearMap.comp_apply,Bar.Averager.alt_bd]

theorem closed_antisym (f : Bar.Z E n) : cocycle (antisym f.val) := by
  refine ⟨alt_antisym _,inv_antisym _,?_⟩
  rw [← antisym_comp]
  funext x
  exact f.property _

theorem antisym_linear (f g : Bar.Z E n) (r : ℝ) :
    antisym (r • f + g).val = r • antisym f.val + antisym g.val := rfl

theorem closed_of_eval {f : Bar.Co E n} (hc : d (eval f) = 0) : f ∈ Bar.Z E n := by
  rw [← eval_comp] at hc
  have he : f.comp (Bar.bd E n) = 0 := Bar.gen_ext fun t => congrFun hc t
  exact fun w => DFunLike.congr_fun he w

def pack {f : C E (n+1)} {D} (hb : supBound f D) : Bar.Co E n :=
  Bar.fromTuple f D (fun t => hb.2 t)

theorem eval_pack {f : C E (n+1)} {D} (hb : supBound f D) (hi : invariant f) :
    eval (pack hb) = f := funext (fun t => Bar.fromTuple_gen hi t)

end
end ZeroSeminorm.Diagonal
