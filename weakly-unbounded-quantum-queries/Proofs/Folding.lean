module

public import Proofs.Tensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A circuit with 2q+1 calls, folded into batches of q+1 and q.
The output vector is recovered as a partial contraction. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {W D A : Type} [Fintype W] [Fintype D] {q r : ℕ}

def contract (u : W × D → ℝ) (v : D → ℝ) : W → ℝ :=
  ∑ j, v j • (fun i => u (i,j))

omit [Fintype W] in
theorem contract_apply (u : W × D → ℝ) (v : D → ℝ) (i : W) :
    contract u v i = ∑ j, v j*u (i,j) := by simp [contract,Finset.sum_apply]

theorem contract_columns (U : Gate W) (u : W × D → ℝ) (v : D → ℝ) :
    contract ((U.columns D).act u) v = U.act (contract u v) := by
  rw [contract,contract,map_sum]
  exact sum_congr rfl fun i _ => (map_smul U.act (v i) (fun j => u (j,i))).symm

def wire (p : W → Option A) (x : Cube A) (v : W → ℝ) (i : W) := address x (p i)*v i

def bend (U : Gate W) (p t : W → Option A) (x : Cube A) (i : W × W) :=
  address x (p i.2) * address x (t i.1) * (U.act (unitAt i.2) i.1 / Real.sqrt (Fintype.card W))

theorem bend_batch [Nonempty W] (U : Gate W) (p t : W → Option A) :
    Batch A (W × W) 2 (bend U p t) := by
  let c (i : W × W) := U.act (unitAt i.2) i.1 / Real.sqrt (Fintype.card W)
  refine ⟨c,fun i => ![p i.2,t i.1],Gate.id _,?_,?_⟩
  · have h : (Fintype.card W:ℝ) ≠ 0 := by positivity
    unfold inner c
    simp only [Fintype.sum_prod_type,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [sum_comm]
    have eq (j : W) : (∑ i, U.act (unitAt j) i * U.act (unitAt j) i / (Fintype.card W:ℝ)) =
        1 / Fintype.card W := by
      rw [← sum_div]
      exact congrArg (· / (Fintype.card W:ℝ)) ((U.preserve _ _).trans (unit_norm _))
    simp [eq,h]
  intro x
  ext i
  simp [phase,Fin.prod_univ_succ,bend,c,Gate.id]

theorem expand_gate (U : Gate W) (v : W → ℝ) (i : W) :
    U.act v i = ∑ j, v j*U.act (unitAt j) i := by
  have e : v = ∑ j, v j • unitAt j := by ext;simp [Finset.sum_apply,unitAt]
  conv => lhs;rw [e,map_sum]
  simp [Finset.sum_apply]

theorem bend_contract (U : Gate W) (p t : W → Option A) (x : Cube A)
    (u : W × D → ℝ) (v : D → ℝ) :
    contract (tensor (bend U p t x) v ∘ (Equiv.prodAssoc W W D).symm) u =
    (Real.sqrt (Fintype.card W))⁻¹ • wire t x (U.act (wire p x (contract u v))) := by
  ext i
  simp only [contract_apply,Fintype.sum_prod_type,tensor,bend,Function.comp_apply,
    Equiv.prodAssoc_symm_apply,Pi.smul_apply,smul_eq_mul,wire]
  rw [expand_gate]
  simp only [wire,contract_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem batch_one {u : Cube A → W → ℝ} (h : Run A W 1 u) : Batch A W 1 u := by
  obtain ⟨v,p,U,hv,he⟩ := h.last rfl
  refine ⟨v 0,fun i _ => p i,U,hv.norm _,fun x => ?_⟩
  rw [he,hv.const rfl x 0]
  simp [phase]

theorem fold_run [Nonempty W] {u : Cube A → W → ℝ} (h : Run A W (2*q+1) u) :
    ∃ (T : Type) (_ : Fintype T) (a : Cube A → W × T → ℝ) (b : Cube A → T → ℝ),
      Batch A (W × T) (q+1) a ∧ Batch A T q b ∧
      ∀ x, contract (a x) (b x) = ((Real.sqrt (Fintype.card W))⁻¹ ^ q) • u x := by
  induction q generalizing u with
  | zero =>
    let e : W ≃ W × Unit := (Equiv.prodPUnit W).symm
    refine ⟨Unit,inferInstance,_,fun _ _ => 1,(batch_one h).change e,?_,?_⟩
    · exact ⟨fun _ => 1,fun _ _ => none,Gate.id _,by simp [inner],by intro x;ext;simp [Gate.id,phase]⟩
    intro x;ext i
    simp [contract_apply,e]
  | succ q ih =>
    obtain ⟨v,t,V,hv,he⟩ := h.last (r:=2*q+2) (by omega)
    obtain ⟨w,p,U,hw,hf⟩ := hv.last rfl
    obtain ⟨T,inst,a,b,ha,hb,hc⟩ := ih hw
    have hh := ((bend_batch U p t).tensor hb).change (Equiv.prodAssoc W W T)
    rw [show 2+q=q+1+1 by omega] at hh
    refine ⟨W × T,inferInstance,_,a,hh.free (V.columns _),ha,?_⟩
    intro x
    rw [contract_columns,bend_contract,hc,he,hf,pow_succ',mul_smul]
    have move (t : W → Option A) (c : ℝ) (v : W → ℝ) : wire t x (c • v) = c • wire t x v := by
      ext i
      simp [wire,mul_left_comm]
    rw [move,map_smul V.act,map_smul U.act,move,map_smul V.act]
    rfl

end WeakQueries
