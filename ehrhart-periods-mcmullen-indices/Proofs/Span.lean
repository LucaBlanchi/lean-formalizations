module

public import Proofs.Series
import Mathlib.Tactic.LinearCombination

/-! Signed formal sums and their realization by positive lists, modulo a
factor 1-X^(a+1). The latter factor cancels the congruence filter on taking slices. -/

@[expose] public section
namespace EhrhartCaps
open PowerSeries

/-- Z-span of H^i V^j with i>0, i+j≤r. -/
inductive Span (a r : ℕ) : Series → Prop
 | mono (u v : ℕ) (h : u+v+1 ≤ r) : Span a r (H^(u+1)*geom a^v)
 | add {F G : Series} : Span a r F → Span a r G → Span a r (F+G)
 | neg {F} : Span a r F → Span a r (-F)

variable {a r s : ℕ} {F G : Series}

namespace Span

theorem sub (hf : Span a r F) (hg : Span a r G) : Span a r (F-G) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem twice (hf : Span a r F) : Span a r (2*F) := by simpa [two_mul] using hf.add hf

theorem mono_rank (hf : Span a r F) (h : r ≤ s) : Span a s F := by
  induction hf with
  | mono u v ht => exact .mono _ _ (ht.trans h)
  | add _ _ h1 h2 => exact h1.add h2
  | neg _ h1 => exact h1.neg

theorem low (hr : 0 < r) : Span a r H := by simpa using Span.mono (a:=a) (r:=r) 0 0 hr

theorem prepend (hf : Span a r F) (b : Bool) : Span a (r+1) (geom (weight a b)*F) := by
  induction hf with
  | mono u v ht =>
    cases b
    · simpa only [weight,Bool.false_eq_true,ite_false,pow_succ' H (u+1),H,mul_assoc]
        using Span.mono (a:=a) (r:=r+1) (u+1) v (by omega)
    · simpa only [weight,ite_true,pow_succ' (geom a),mul_left_comm (geom a)]
        using Span.mono (a:=a) (r:=r+1) u (v+1) (by omega)
  | add _ _ h1 h2 => rw [mul_add]; exact h1.add h2
  | neg _ h1 => rw [mul_neg]; exact h1.neg

theorem light (hf : Span a r F) : Span a (r+1) (H*F) := hf.prepend false
theorem heavy (hf : Span a r F) : Span a (r+1) (geom a*F) := hf.prepend true

theorem regular (ha : 0 < a) (hf : Span a r F) :
    IsPolynomial fun n => coeff (a^2*n) F := by
  induction hf with
  | mono u v _ => exact monoPoly ha u v
  | add _ _ h1 h2 => simp only [map_add]; exact h1.add h2
  | neg _ h1 => simpa [map_neg,← Pi.neg_def] using IsPolynomial.zero.sub h1

theorem cone (a : ℕ) (c : Cone) : Span a c.rank (gen a c) := by
  have h : Span a 1 H := low (by decide)
  have h' := h.mono_rank (show 1 ≤ 2 by decide)
  induction c with
  | ray => exact h
  | A => exact h.light
  | B => exact h.heavy
  | C => exact h.light.add (h.heavy.sub h').twice
  | D => exact (h.light.twice.sub h').add (h.heavy.sub h').twice
  | extend b _ ih => exact ih.prepend b

end Span

/-- Nonempty unsigned sums in transverse dimension r, allowing adjustments
whose contribution to the count is polynomial. -/
inductive Realizes (a r : ℕ) : Series → Prop
  | cone (c : Cone) (h : c.rank = r) : Realizes a r (gen a c)
  | add {F G : Series} : Realizes a r F → Realizes a r G → Realizes a r (F+G)
  | adjust {F G E : Series} {t : ℕ} : Realizes a r F → Span a t E → F-G = (1-X^(a+1))*E → Realizes a r G

theorem cancel_geom (ha : 0 < a) :
    H + geom a - 1 = (1-X^(a+1))*(geom a*H) := by
  have e : (1-X)*H = 1 := by simpa using inv_geom (a:=1) (by decide)
  calc
    _ = H * ((1-X^a)*geom a) + geom a * ((1-X)*H) - ((1-X^a)*geom a)*((1-X)*H) := by
      rw [inv_geom ha,e]; ring
    _ = _ := by ring

namespace Realizes

theorem prepend (hf : Realizes a r F) (b : Bool) : Realizes a (r+1) (geom (weight a b)*F) := by
  induction hf with
  | cone c h => exact .cone (.extend b c) (by rw [Cone.rank,h])
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | adjust _ he h ih => exact ih.adjust (he.prepend b) (by rw [← mul_sub,h,mul_left_comm])

theorem raise_rank (ha : 0 < a) (hf : Realizes a r F) (h : Span a s F) :
    Realizes a (r+1) F := by
  refine ((hf.prepend false).add (hf.prepend true)).adjust h.light.heavy ?_
  change H*F + geom a*F - F = _
  rw [← mul_assoc (geom a), ← mul_assoc (1-X^(a+1)), ← cancel_geom ha]
  ring

theorem base (ha : 0 < a) : Realizes a 2 H ∧ Realizes a 2 (-H) ∧
    Realizes a 2 (H*H) ∧ Realizes a 2 (-(H*H)) ∧ Realizes a 2 (geom a*H) ∧
    Realizes a 2 (-(geom a*H)) := by
  have A : Realizes a 2 (H*H) := .cone .A rfl
  have B : Realizes a 2 (geom a*H) := .cone .B rfl
  have C : Realizes a 2 (H*H+2*(geom a*H-H)) := .cone .C rfl
  have D : Realizes a 2 (2*(H*H)-H+2*(geom a*H-H)) := .cone .D rfl
  have e := (Span.low (a:=a) (r:=1) (by decide)).light.heavy
  have ec : (1-X^(a+1))*(geom a*(H*H)) = (H+geom a-1)*H := by
    rw [cancel_geom ha]; ring
  have negH : Realizes a 2 (-H) := D.adjust e.twice (by rw [mul_left_comm _ 2,ec]; ring)
  refine ⟨(A.add B).adjust e (by rw [ec];ring),negH,A,
    C.adjust e.twice (by rw [mul_left_comm _ 2,ec];ring),B,?_⟩
  exact (A.add negH).adjust e (by rw [ec];ring)

theorem signed_mono (ha : 0 < a) (hr : 2 ≤ r) {u v : ℕ} (h : u+v+1 ≤ r) :
    Realizes a r (H^(u+1)*geom a^v) ∧ Realizes a r (-(H^(u+1)*geom a^v)) := by
  induction r,hr using Nat.le_induction generalizing u v with
  | base =>
    obtain ⟨p,q,x,y,z,w⟩ := Realizes.base ha
    have e : (u=0 ∧ v=0) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1) := by omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using And.intro p q
    · simpa [sq] using And.intro x y
    · simpa [mul_comm] using And.intro z w
  | succ r hr ih =>
    by_cases h0 : u+v+1 ≤ r
    · obtain ⟨p,q⟩ := ih h0
      have e := Span.mono (a:=a) u v h0
      exact ⟨p.raise_rank ha e,q.raise_rank ha e.neg⟩
    obtain _|u := u
    · obtain _|v := v
      · omega
      obtain ⟨p,q⟩ := ih (u:=0) (v:=v) (by omega)
      simpa only [weight,ite_true,mul_neg,pow_succ' (geom a),mul_left_comm (geom a)]
        using And.intro (p.prepend true) (q.prepend true)
    · obtain ⟨p,q⟩ := ih (u:=u) (v:=v) (by omega)
      simpa only [weight,Bool.false_eq_true,ite_false,pow_succ' H (u+1),H,mul_assoc,mul_neg]
        using And.intro (p.prepend false) (q.prepend false)

theorem of_span (ha : 0 < a) (hr : 2 ≤ r) (hf : Span a r F) :
    Realizes a r F ∧ Realizes a r (-F) := by
  induction hf with
  | mono u v h => exact signed_mono ha hr h
  | neg _ ih => simpa using ih.symm
  | add _ _ ih ik => exact ⟨ih.1.add ik.1,by simpa [neg_add] using ik.2.add ih.2⟩

end Realizes
end EhrhartCaps
