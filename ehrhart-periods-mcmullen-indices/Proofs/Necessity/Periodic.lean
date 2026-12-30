module
public import Proofs.Necessity.Difference

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

def Per (D : ℕ) (f : Seq) : Prop := ∀ n : ℤ, f (n+D) = f n
variable {D h i : ℕ} {f : Seq}

theorem Per.down (p : Per D f) (n : ℤ) : f (n-D) = f n := by
  simpa using (p (n-D)).symm

theorem Per.move (p : Per D f) (n : ℤ) (i : ℕ) : f (n+i*(D:ℤ)) = f n := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,p,ih]

theorem Per.it (p : Per D f) (h i : ℕ) : Per D (diff h i f) := by
  induction i with
  | zero => exact p
  | succ i ih =>
    intro n
    rw [step,step,ih,add_sub_right_comm,ih]

theorem Per.kill (p : Per D f) (hD : 0 < D) (e : Ends f) : f = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 e
  ext n
  rw [← p.move n (N-n).toNat]
  exact hN _ (by nlinarith [show N-n ≤ (↑(N-n).toNat : ℤ) by omega])

theorem Per.drop (p : Per D f) (hd : 0 < D) (e : Per h (Δ h f)) : Δ h f = 0 := by
  have move (n : ℤ) (i : ℕ) : f (n+i*(h:ℤ)) = f n + i * Δ h f n := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he := e.move n (i+1)
      change f _ - f _ = _ at he
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_sub_cancel_right,ih] at he
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      push_cast
      linarith
  ext n
  have he := move n D
  rw [mul_comm (D:ℤ),p.move] at he
  exact (mul_eq_zero.mp (show (D:ℚ) * Δ h f n = 0 by linarith)).resolve_left (by positivity)

theorem Per.of_diff (p : Per D f) (hd : 0 < D) (e : diff h i f = 0) : Per h f := by
  induction i generalizing f with
  | zero => rw [init] at e; rw [e]; intro; rfl
  | succ i ih =>
    rw [succ] at e
    have hh := p.drop hd (ih (p.it h 1) e)
    intro n
    have a := congrFun hh (n+h)
    simpa [Δ, sub_eq_zero] using a

def periodic (D : ℕ) (c : ℕ → ℚ) : Seq := fun n => c (n % D).toNat

theorem per_periodic (D : ℕ) (c : ℕ → ℚ) : Per D (periodic D c) := by
  intro n
  simp [periodic]

theorem periodic_nat {c : ℕ → ℚ} (e : ∀ n, c (n+D) = c n) (n : ℕ) :
    periodic D c n = c n := by
  have aux (n k : ℕ) : c (n+D*k) = c n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← add_assoc,e,ih]
  simp only [periodic, ← Int.natCast_emod,Int.toNat_natCast]
  rw [← aux (n%D) (n/D),Nat.mod_add_div]

theorem periodic_more {c : ℕ → ℚ} (hd : 0 < D) (e : ∀ n, c (n+D) = c n)
    (u : ∀ n, c (n+h) = c n) : Per h (periodic D c) := by
  let a := periodic D c
  have pe : Per D a := per_periodic _ _
  have z : Ends (Δ h a) := by
    filter_upwards [eventually_ge_atTop (h:ℤ)] with n hn
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = k + (h:ℤ) := ⟨(n-h).toNat,by omega⟩
    rw [Δ, hk,add_sub_cancel_right,← Nat.cast_add]
    unfold a
    rw [periodic_nat e,periodic_nat e,u,sub_self]
  exact pe.of_diff (i := 1) hd ((pe.it h 1).kill hd z)

end EhrhartCaps.Nec
