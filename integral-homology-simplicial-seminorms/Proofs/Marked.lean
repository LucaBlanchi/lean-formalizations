module

public import Proofs.TreeRestriction

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {E : Type} [Group E] {n : ℕ} {f : C E (n+3)}

def embedding (E : Type) [Group E] : E →* Q (Double E) where
  toFun x _ b := inc b x
  map_one' := by funext i b; exact map_one _
  map_mul' a b := by funext i j; exact map_mul _ _ _

theorem emb_injective : Function.Injective (embedding E) := by
  intro x y he
  have hh : inc false x = inc false y := congrFun (congrFun he 0) false
  simpa only [proj_inc] using congrArg (proj false) hh

theorem same_emb {x y : E} {i} (h : same i (embedding E x) (embedding E y)) : x = y := by
  obtain ⟨j,hj⟩ := avoid [i] (by simp)
  have he : inc false x = inc false y := congrFun (h.2 j (by simpa using hj)) false
  simpa only [proj_inc] using congrArg (proj false) he

theorem tree_path (ha : alt f) (z : Fin (n+3) → Double E) (x : E)
    {k l m : Fin (n+3)} (hk : k ≠ m) (hl : l ≠ m)
    (hx : z k = inc false x) (hy : z l = inc true x) (hz : z m = 1) :
    treeSum f z = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro v
  apply mul_eq_zero_of_right
  by_contra hn
  have hv := ha.no_repeat _ hn
  by_cases h : v = vertex false 1
  · have h' : v ≠ vertex true (1:Double E) := by
      intro he
      rw [h] at he
      exact Bool.false_ne_true (congrArg Sigma.fst he)
    exact hl (hv (show view v (z l) = view v (z m) by rw [hy,hz,edge_constant h']))
  exact hk (hv (show view v (z k) = view v (z m) by rw [hx,hz,edge_constant h]))

theorem pair_zero (ha : alt f) (hi : invariant f)
    (w : Fin (n+1) → Q (Double E)) (i : I) (hw : inside i w)
    (m : Fin (n+1)) (z x : E) (hz : w m = embedding E z) :
    treeSum f (aligned i (embedding E x) w) = 0 := by
  rw [← inv_tree hi (inc false z⁻¹)]
  refine tree_path ha _ (z⁻¹*x) (k := 0) (l := Fin.succ 0) (m := m.succ.succ)
    (Ne.symm (Fin.succ_ne_zero _)) (fun e => Fin.succ_ne_zero _ ((Fin.succ_injective _ e).symm)) ?_ ?_ ?_
  · rw [map_mul];rfl
  · simp only [aligned,prep_succ,prep_zero,(hw 0 m).1,hz]
    change inc false z⁻¹ * (inc false z * (inc true z)⁻¹ * inc true x) = _
    rw [map_inv,mul_assoc,inv_mul_cancel_left,map_mul,map_inv]
  · simp only [aligned,prep_succ,Function.comp_apply,hz]
    change inc false z⁻¹ * inc false z = _
    rw [map_inv,inv_mul_cancel]

theorem beta_marked (hn : 1 ≤ n) (ha : alt f) (hi : invariant f)
    {w : Fin (n+2) → Q (Double E)} (i : I)
    (hm : ∀ a b, a ≠ b → w a ∈ (embedding E).range ∨ w b ∈ (embedding E).range) :
    beta i (treeSum f) w = 0 := by
  by_contra he
  obtain ⟨k,hk⟩ := beta_nonzero he
  obtain ⟨hh,hf⟩ := segment_ne hk
  by_cases hout : w k ∈ (embedding E).range
  · obtain ⟨x,hx⟩ := hout
    obtain ⟨a,b,ha',hb',hab⟩ := avoid_two [k] (by simp;omega)
    rcases hm a b hab with ⟨z,hz⟩ | ⟨z,hz⟩
    · obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq (show a ≠ k by simpa using ha')
      rw [← hx] at hf
      exact hf (pair_zero ha hi _ _ hh m z x hz.symm)
    · obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq (show b ≠ k by simpa using hb')
      rw [← hx] at hf
      exact hf (pair_zero ha hi _ _ hh m z x hz.symm)
  obtain ⟨a,b,ha',hb',hab⟩ := avoid_two [k] (by simp;omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha' hb'
  obtain ⟨x,hx⟩ := (hm a k ha').resolve_right hout
  obtain ⟨y,hy⟩ := (hm b k hb').resolve_right hout
  have hs := face_same hh ha' hb'
  rw [← hx,← hy] at hs
  have heq : w a = w b := hx.symm.trans ((congrArg _ (same_emb hs)).trans hy)
  exact hab ((alt_beta i (alt_tree ha)).no_repeat _ he heq)

end
end ZeroSeminorm.Diagonal
