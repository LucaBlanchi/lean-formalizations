module
public import Proofs.Walk
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical
variable {X : Type} [Fintype X]

open Letter

def shifts : Multiplicative ℤ →* Perm ℚ where
  toFun x := Equiv.addRight ((x.toAdd : ℤ) : ℚ)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp; ring

def inc := shifts (Multiplicative.ofAdd 1)
theorem zshift (n : ℤ) (x : ℚ) : (inc ^ n) x = x + n := by
  rw [inc,← map_zpow]
  simp [shifts]

theorem detect (n : ℤ) (h : inc^n = 1) : n = 0 := by
  have k := zshift n 0
  rw [h] at k
  simpa using k.symm

theorem height_read (w : Word) : read (1 : Perm ℚ) inc w = inc ^ ht w := by
  induction w with
  | nil => simp [read]
  | cons x w ih =>
    rw [ht_cons,zpow_add,← ih]
    cases x <;> simp [read,step,val]

theorem exact_read {q i : ℤ} {w : Word} (r : Walk q w i) {G : Type} [Group G]
    (A T : G) (h : T*A=A^q*T) : read A T w = A^i := by
  induction r with
  | empty => simp [read]
  | pos => simp [read,val]
  | neg => simp [read,val]
  | join _ _ a b => rw [app,a,b,zpow_add]
  | @wrap u i r ih =>
    have e : MulAut.conj T A = A^q := by rw [MulAut.conj_apply,h,mul_inv_cancel_right]
    change read A T ([up] ++ (u ++ [down])) = _
    rw [app,app,ih]
    simp [read,val,← mul_assoc,← MulAut.conj_apply,map_zpow,e,zpow_mul]

theorem parse_null {q : ℤ} (hq : 2 ≤ q.natAbs) {w : Word} (h : Null q w) :
    ∃ a b : Word, w=a++b ∧ Walk q (b++a) 0 := by
  have k := h (Perm ℚ) 1 inc (by simp)
  rw [height_read] at k
  obtain ⟨a,b,rfl,g⟩ := rotation (detect _ k)
  obtain ⟨i,r⟩ := parse q _ (by rw [ht_app,add_comm,← ht_app]; exact detect _ k) g
  have nz : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  let t := Equiv.mulLeft₀ (q:ℚ) nz
  have e : t*inc=inc^q*t := by
    ext x; rw [Perm.mul_apply,Perm.mul_apply,zshift]; simp [t,inc,shifts]; ring
  have hi := h _ inc t e
  rw [app,mul_eq_one_comm,← app,exact_read r _ _ e] at hi
  exact ⟨a,b,rfl,detect i hi ▸ r⟩

theorem rotate_dist (A T : Perm X) (a b : Word) :
    dist (read A T (a++b)) 1 = dist (read A T (b++a)) 1 := by
  rw [app,app,← left (read A T b),mul_one,← mul_assoc,
    ← right (read A T b * read A T a) 1 (read A T b),one_mul]

end BSStability
