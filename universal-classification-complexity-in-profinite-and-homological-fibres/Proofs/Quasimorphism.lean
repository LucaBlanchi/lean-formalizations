module

public import Proofs.Bar

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G H D : Type} [Group G] [Group D] [Group H]

def Homogeneous (U : Subgroup G) (f : G → ℝ) (c : ℝ) :=
  (∀ x ∈ U, ∀ n : ℕ, f (x^n) = n * f x) ∧
  (∀ x ∈ U, ∀ y ∈ U, |f (x*y) - f x - f y| ≤ c)

variable {f : G → ℝ} {U : Subgroup G} {c : ℝ}

lemma squeeze (a b c : ℝ) (h : ∀ n : ℕ, |n*a - n*b| ≤ c) : a = b := by
  by_contra hn
  have he := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hN⟩ := exists_nat_gt (c / |a-b|)
  rw [div_lt_iff₀ he] at hN
  specialize h n
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact hN.not_ge h

lemma Homogeneous.invariant (h : Homogeneous U f c) {x y z : G} (hx : x ∈ U)
    (hy : y ∈ U) (hz : z ∈ U) (e : x*y = z*x) : f y = f z := by
  apply squeeze _ _ (2*c)
  intro n
  have e' : x*y^n = z^n*x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,e,mul_assoc]
  have h₁ := abs_le.mp (h.2 _ hx _ (U.pow_mem hy n))
  have h₂ := abs_le.mp (h.2 _ (U.pow_mem hz n) _ hx)
  rw [e',h.1 _ hy] at h₁
  rw [h.1 _ hz] at h₂
  rw [abs_le]
  constructor <;> linarith

lemma Homogeneous.vanish (h : Homogeneous U f c) {p : G →* D}
    (he : ∃ x ∈ U, ∃ n : ℕ, 1 < n ∧ ∀ g, p g = 1 → x*g = g^n*x)
    (g : G) (hg : g ∈ U) (hp : p g = 1) : f g = 0 := by
  obtain ⟨x,hx,n,hn,hh⟩ := he
  have e := h.invariant hx hg (U.pow_mem hg n) (hh g hp)
  rw [h.1 _ hg] at e
  have ho : (1:ℝ) < n := by exact_mod_cast hn
  exact (mul_eq_zero.mp (show ((n:ℝ)-1) * f g = 0 from by rw [sub_mul,one_mul,← e,sub_self])).resolve_left
    (sub_ne_zero.mpr ho.ne')

lemma Homogeneous.flat (h : Homogeneous U f c) {p : G →* D}
    (he : ∃ x ∈ U, ∃ n : ℕ, 1 < n ∧ ∀ g, p g = 1 → x*g = g^n*x)
    (x y : G) (hx : x ∈ U) (hy : y ∈ U) (hp : p x = p y) : f x = f y := by
  apply squeeze _ _ c
  intro n
  have ha := U.pow_mem hx n
  have hb := U.pow_mem hy n
  have hc := U.mul_mem (U.inv_mem hb) ha
  have e := h.2 _ hb _ hc
  rwa [h.vanish he _ hc (by simp [hp]),mul_inv_cancel_left,h.1 _ hx,h.1 _ hy,sub_zero] at e

end ProfiniteFibres.Bounded
