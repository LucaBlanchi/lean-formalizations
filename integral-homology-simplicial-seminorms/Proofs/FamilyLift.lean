module

public import Proofs.Filling
public import Proofs.Ultralimit
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Diagonal
open scoped Classical
noncomputable section

abbrev Seq := BoundedContinuousFunction ℕ ℝ

variable {E ι : Type} [Group E] (k : ι → ℕ)
    (f : ι → Bar.Co E 3) (hf : ∀ i, ‖f i‖ ≤ 1) (hx : ∀ i, f i ∈ Exact (Bar.bd E 2))


theorem has_primitive {g : Bar.Co E 3} (h : g ∈ Exact (Bar.bd E 2)) :
    ∃ b : C E 3, alt b ∧ invariant b ∧ d b = antisym g := by
  obtain ⟨u,hu⟩ := h
  let b : C E 3 := fun t => u ((signedAction E).alt 2 (Bar.gen t))
  refine ⟨b,?_,fun a t => by simp only [b,Bar.gen_inv],?_⟩
  · intro t σ
    simp only [b,signed_action,signed_perm,map_smul,smul_eq_mul]
  · funext t
    change _ = g ((signedAction E).alt 3 (Bar.gen t))
    rw [← hu,← Bar.Averager.alt_bd,Bar.bd_gen,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl

include hf

theorem combined_bound (a : Seq) : supBound
    (Family.total (a ∘ k) (fun i => antisym (f i))) ‖a‖ :=
  ⟨norm_nonneg _,Family.bound (by decide) (fun _ => alt_antisym _) (norm_nonneg _)
    (fun i => a.norm_coe_le_norm (k i)) (fun i t => ((bound_antisym _).2 t).trans (hf i))⟩

def combine (a : Seq) : Bar.Co (Multiple ι E) 3 := pack (combined_bound k f hf a)

theorem value (a : Seq) : eval (combine k f hf a) =
    Family.total (a ∘ k) (fun i => antisym (f i)) :=
  eval_pack _ (Family.inv _ (fun i => inv_antisym (f i)))

theorem combine_bound (a : Seq) : ‖combine k f hf a‖ ≤ ‖a‖ := by
  apply Bar.norm_of_gens _ (norm_nonneg _)
  intro x
  change |eval _ x| ≤ _
  rw [value]
  exact (combined_bound k f hf a).2 _

include hx in
theorem combine_exact (a : Seq) : combine k f hf a ∈ Exact (Bar.bd _ 2) := by
  choose b ha hi hd using fun i => has_primitive (hx i)
  apply exact_packed (Family.inv (a ∘ k) hi)
  rw [Family.differential (by decide) _ ha,value]
  exact congrArg (Family.total (a ∘ k)) (funext hd)

theorem combine_linear (a b : Seq) (r : ℝ) :
    combine k f hf (r • a + b) = r • combine k f hf a + combine k f hf b := by
  apply Bar.gen_ext
  intro t
  change eval (combine _ _ _ _) t = r * eval (combine _ _ _ _) t + eval (combine _ _ _ _) t
  rw [value,value,value]
  exact congrFun (Family.linear (by decide) (a ∘ k) (b ∘ k)
    (fun i => alt_antisym (f i)) r) t

theorem combine_on (a : Seq) (i : ι) (x : Bar.C E 3) :
    combine k f hf a (Bar.induced (inc i) _ x) = a (k i) * f i ((signedAction E).alt 3 x) := by
  have H : (combine k f hf a).comp (Bar.induced (inc i) 3) =
      a (k i) • (f i).comp ((signedAction E).alt 3) := by
    apply Bar.gen_ext
    intro t
    rw [ContinuousLinearMap.comp_apply,Bar.induced_gen]
    change eval (combine k f hf a) (inc i ∘ t) = _
    rw [value]
    exact Family.on_edge (by decide) _ (fun i => alt_antisym (f i))
      (fun i => inv_antisym (f i)) t i
  exact DFunLike.congr_fun H x

def bundle : Seq →ₗ[ℝ] Exact (Bar.bd (Multiple ι E) 2) where
  toFun a := ⟨combine k f hf a,combine_exact k f hf hx a⟩
  map_add' a b := by
    apply Subtype.ext
    have H := combine_linear k f hf a b 1
    rw [one_smul,one_smul] at H
    exact H
  map_smul' r a := by
    apply Subtype.ext
    have H := combine_linear k f hf a (0:Seq) r
    have H0 : combine k f hf 0 = 0 := by
      have hh := combine_linear k f hf 0 0 1
      rw [one_smul,zero_add,one_smul] at hh
      exact add_left_cancel (hh.symm.trans (add_zero _).symm)
    rw [add_zero,H0,add_zero] at H
    exact H

end
end ZeroSeminorm.Obstruction
