module
public import Proofs.Rate
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
variable {X : Type} [Fintype X]


theorem change_cost (w : Word) (A T C S : Perm X) :
    dist (read A T w) (read C S w) ≤ w.length * (dist A C + dist T S) := by
  induction w with
  | nil => simp [read]
  | cons x w ih =>
    rw [List.length_cons,Nat.cast_succ,add_one_mul,add_comm]
    have h : dist (val A T x) (val C S x) ≤ dist A C + dist T S := by
      cases x <;> simp only [val,inv] <;> linarith [nonneg A C,nonneg T S]
    simpa only [read,List.map_cons,List.prod_cons] using
      (mul (val A T x) (read A T w) (val C S x) (read C S w)).trans (add_le_add h ih)

theorem compare (q : ℤ) {δ : ℝ} (hd : 0 ≤ δ) : W q δ ≤ SR q δ := by
  by_cases e : (WSet q δ).Nonempty
  · apply csSup_le e
    rintro _ ⟨Y,i,s,A,T,w,d,r,_,h,rfl⟩
    refine le_csSup (upper _ _) ⟨Y,i,s,A,T,d,?_⟩
    intro C S g
    have z := change_cost w A T C S
    rw [h _ _ _ g,mul_comm (w.length:ℝ)] at z
    exact (div_le_iff₀ (by exact_mod_cast List.length_pos_iff.mpr r : 0 < (w.length:ℝ))).mpr z
  rw [W,Set.not_nonempty_iff_eq_empty.mp e, Real.sSup_empty]
  exact le_csSup (upper _ _) ⟨Unit,inferInstance,inferInstance,1,1,by simpa using hd,
    fun _ _ _ => add_nonneg (nonneg _ _) (nonneg _ _)⟩
end BSStability
