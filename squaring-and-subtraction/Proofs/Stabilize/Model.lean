module

public import Proofs.Stabilize.Equal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A register is described by a rational multiple of the logarithm at
the cut and an integer residual. The approximation is uniform across
all moderate choices of magnification. Equality with the leading term
also carries an exact arithmetic certificate S. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology

def Ratio (a : ℝ) : Prop := ∃ k l : ℕ, 0 < l ∧ a*l = k

variable {a b : ℝ}

lemma Ratio.nonneg (h : Ratio a) : 0 ≤ a := by
  obtain ⟨k,l,p,e⟩ := h
  exact nonneg_of_mul_nonneg_left (e.ge.trans' (by positivity)) (by positivity)

lemma Ratio.add (h : Ratio a) (g : Ratio b) : Ratio (a+b) := by
  obtain ⟨k,l,p,e⟩ := h
  obtain ⟨m,n,q,f⟩ := g
  refine ⟨k*n+m*l,l*n,by positivity,?_⟩
  push_cast
  rw [←e,←f];ring

lemma Ratio.shift (h : Ratio a) (j : ℕ) : Ratio (a/2^j) := by
  obtain ⟨k,l,p,e⟩ := h
  refine ⟨k,l*2^j,by positivity,?_⟩
  push_cast
  rw [←e];field_simp

structure Fit (d : Seq) (D : ℕ → ℝ) (v : ℝ) (x s : Seq)
    (S : ℕ → Prop) (a : ℝ) (u : Seq) : Prop where
  ratio : Ratio a
  positive : ∀ᶠ n in F, 0 < x n
  residual : ∀ᶠ n in F, 0 < u n
  limit : Lim (raw x s) (a*v)
  lower : ∀ᶠ n in F, a*D n ≤ raw x s n
  exactAt : ∀ᶠ n in F, a*D n = raw x s n → S n
  control : ∀ q : Seq, Moderate d q → Controlled u s q
  error : ∀ q : Seq, Moderate d q → Lim (err D x u s q a) 0

def Model (d : Seq) (D : ℕ → ℝ) (v : ℝ) (x s : Seq) (S : ℕ → Prop) : Prop :=
  ∃ a u, Fit d D v x s S a u

variable {d x y s u w : Seq} {D : ℕ → ℝ} {v : ℝ} {S T U : ℕ → Prop}

lemma Model.congr (h : Model d D v x s S) (e : x =ᶠ[F] y) :
    Model d D v y s S := by
  obtain ⟨a,u,f⟩ := h
  have eq : raw x s =ᶠ[F] raw y s := e.mono fun _ en => by unfold raw;rw [en]
  refine ⟨a,u,f.ratio,(e.and f.positive).mono fun _ ⟨r,p⟩ => p.trans_eq r,
    f.residual,f.limit.congr' eq,?_,?_,f.control,?_⟩
  · exact (eq.and f.lower).mono fun _ ⟨r,p⟩ => p.trans_eq r
  · exact (eq.and f.exactAt).mono fun _ ⟨r,p⟩ h => p (h.trans r.symm)
  intro q hq
  refine (f.error q hq).congr' ?_
  filter_upwards [eq] with n hn
  unfold err;rw [hn]

lemma Model.product (h : Model d D v x s S) (g : Model d D v y s T)
    (e : ∀ᶠ n in F, S n → T n → U n) :
    Model d D v (fun n => x n*y n) s U := by
  obtain ⟨a,u,f⟩ := h
  obtain ⟨b,w,k⟩ := g
  have eq : (fun n => raw x s n + raw y s n) =ᶠ[F] raw (fun n => x n*y n) s := by
    filter_upwards [f.positive,k.positive] with n p r
    unfold raw;rw [lg_prod p r,add_div]
  refine ⟨a+b,fun n => u n*w n,f.ratio.add k.ratio,
    (f.positive.and k.positive).mono fun _ p => Nat.mul_pos p.1 p.2,
    (f.residual.and k.residual).mono fun _ p => Nat.mul_pos p.1 p.2,?_,?_,?_,?_,?_⟩
  · rw [add_mul];exact (f.limit.add k.limit).congr' eq
  · filter_upwards [eq,f.lower,k.lower] with n r l m
    rw [add_mul,←r]
    exact add_le_add l m
  · filter_upwards [eq,f.lower,k.lower,f.exactAt,k.exactAt,e] with n r l m p t z
    rw [add_mul,←r]
    intro a'
    exact z (p (by linarith)) (t (by linarith))
  · exact fun q hq => (f.control q hq).mul (k.control q hq) f.residual k.residual
  intro q hq
  have z := (f.error q hq).add (k.error q hq)
  rw [add_zero] at z
  refine z.congr' ?_
  filter_upwards [eq,f.residual,k.residual] with n r l m
  unfold err zoom
  rw [←r,lg_prod l m];ring

lemma Fit.sum (f : Fit d D v x s S a u) (k : Fit d D v y s T b w)
    (p : 0 < v) (g : Large (fun n => s n-d n)) (h : b ≤ a) :
    Model d D v (fun n => x n+y n) s U := by
  have pos := (f.positive.and k.positive).mono (fun n e => Nat.add_pos_left e.1 (y n))
  have lim := add_limit f.positive k.positive (large_of_gap g) f.limit k.limit
    (mul_le_mul_of_nonneg_right h p.le)
  have strict : ∀ᶠ n in F, a*D n < raw (fun j => x j+y j) s n := by
    filter_upwards [f.positive,k.positive,f.lower] with n l m t
    exact t.trans_lt (raw_lt l (Nat.lt_add_of_pos_right m))
  have cert : ∀ᶠ n in F, a*D n = raw (fun j => x j+y j) s n → U n :=
    strict.mono fun _ t e => (t.ne e).elim
  rcases h.eq_or_lt with rfl|lt
  · exact ⟨_,fun n => u n+w n,f.ratio,pos,
      (f.residual.and k.residual).mono fun n e => Nat.add_pos_left e.1 (w n),
      lim,strict.mono fun _ t => t.le,cert,
      fun q hq => (f.control q hq).add (k.control q hq) f.residual k.residual,
      fun q hq => sum_error f.positive k.positive f.residual k.residual (f.error q hq) (k.error q hq)⟩
  refine ⟨_,u,f.ratio,pos,f.residual,lim,strict.mono fun _ t => t.le,cert,f.control,?_⟩
  intro q hq
  have z := (f.error q hq).add (negligible f.limit k.limit (mul_lt_mul_of_pos_right lt p)
    f.positive k.positive g hq)
  rw [add_zero] at z
  refine z.congr' (Eventually.of_forall fun _ => ?_)
  unfold err;ring

lemma Model.sum (h : Model d D v x s S) (k : Model d D v y s T)
    (p : 0 < v) (g : Large (fun n => s n-d n)) :
    Model d D v (fun n => x n+y n) s U := by
  obtain ⟨a,u,f⟩ := h
  obtain ⟨b,w,t⟩ := k
  rcases le_total b a with l|l
  · exact f.sum t p g l
  exact (t.sum f p g l).congr (Eventually.of_forall fun _ => add_comm _ _)

end AMC.Stabilize
