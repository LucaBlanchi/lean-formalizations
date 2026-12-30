module

public import Proofs.Stabilize.Leading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Along any sequence of bounded excess and unbounded heights,
the final square can be removed at no extra cost. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Polynomial Cost

variable {p : ℤ[X]} {t r H : Seq} {C : ℕ}

lemma input_limit (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t) (C : ℕ) :
    Lim (fun n => lg (input p (t n))/2^(t n+C)) (p.natDegree / (2:ℝ)^C) := by
  let δ : ℝ := p.natDegree/2^C
  have u : Large (cut t C) := tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) g
  have l := (tendsto_const_nhds (x:=δ)).sub (tiny u)
  have h := (tendsto_const_nhds (x:=δ)).add (tiny u)
  rw [sub_zero] at l
  rw [add_zero] at h
  have e := (g.eventually (poly_bounds hp hd)).mono fun _ z => coarse_scale (C:=C) hd z.2.1 z.2.2.1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l h (e.mono fun _ z => z.1)
    (e.mono fun _ z => z.2)

lemma series_of_lengths (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (len : ∀ᶠ n in F, length (input p (t n) ^ (2^H n)) ≤ r n)
    (e : ∀ n, r n = t n + C + H n) :
    ∃ (A : Chains) (W : Words), Series A W r ∧
      (∀ᶠ n in F, A n (r n) = input p (t n) ^ (2^H n)) ∧
      (∀ᶠ n in F, level A r n = lg (input p (t n))/2^(t n+C)) ∧
      Lim (level A r) (p.natDegree/(2:ℝ)^C) := by
  have pick : ∀ᶠ n in F, ∃ a : Seq, Chain a (r n) ∧ a (r n) = input p (t n) ^ (2^H n) ∧
      Monotone a ∧ 2 ≤ a 1 := by
    filter_upwards [g.eventually (Simulation.scale_lower hp hd),len] with n b l
    have big := one_lt_pow₀ b.1 (by positivity : 2^H n ≠ 0)
    exact (longer (by omega) l).ordered big
  obtain ⟨A,u⟩ := choose_eventual pick
  have ch := u.mono fun _ z => z.1
  have out := u.mono fun _ z => z.2.1
  have eq : ∀ᶠ n in F, level A r n = lg (input p (t n))/2^(t n+C) := by
    filter_upwards [out] with n hn
    unfold level raw val
    rw [hn,lg_pow,e,pow_add]
    push_cast;field_simp
  have lim : Lim (level A r) (p.natDegree/(2:ℝ)^C) :=
    (input_limit hp hd g C).congr' (eq.mono fun _ z => z.symm)
  have small : 1/(2:ℝ)^(C+1) < p.natDegree/2^C := by
    rw [pow_succ]
    have := show (1:ℝ) ≤ p.natDegree by exact_mod_cast hd
    field_simp;linarith
  have low := lim.eventually (le_mem_nhds small)
  let _ : Inhabited Word := ⟨⟨default,default,default⟩⟩
  obtain ⟨W,hw⟩ := choose_eventual (ch.mono fun _ z => plays z)
  refine ⟨A,W,⟨ch,u.mono fun _ z => z.2.2.1,u.mono fun _ z => z.2.2.2,hw,
    ⟨_,by positivity,low⟩,⟨6*(C+1)+1,?_⟩⟩,out,eq,lim⟩
  exact (ch.and low).mono fun _ z => z.1.linear_few z.2

lemma collapse (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t) (u : Large H)
    (len : ∀ᶠ n in F, length (input p (t n) ^ (2^H n)) ≤ t n+C+H n) :
    ∀ᶠ n in F, length (input p (t n) ^ (2^(H n-1))) ≤ t n+C+(H n-1) := by
  let r := fun n => t n+C+H n
  obtain ⟨A,W,h,out,eq,lim⟩ := series_of_lengths hp hd g (C:=C) (r:=r) len (fun _ => rfl)
  obtain ⟨M,b⟩ := h.few
  obtain ⟨L,hL⟩ := separate A t M
  let d := cut t L
  have dr : ∀ᶠ n in F, d n < r n := by
    filter_upwards [u.eventually (eventually_gt_atTop L)] with n hn
    unfold d cut r;omega
  have dp : ∀ᶠ n in F, 0 < d n := (g.eventually (eventually_gt_atTop 0)).mono
    fun _ e => e.trans_le (Nat.le_add_right _ _)
  obtain ⟨v,_,pv,base⟩ := h.known (dr.mono fun _ e => e.le) dp
  obtain ⟨B,hB⟩ := h.shorten dr
  have family : CutFamily A B W d r v := ⟨h,hB,dr,pv,base⟩
  obtain ⟨a,y,f⟩ := family.late (dr.mono fun _ e => e.le)
    (Eventually.of_forall fun _ => le_rfl) b (hL L le_rfl)
  have preChain : ∀ᶠ n in F, Reaches (val A d n) (t n+L) := by
    filter_upwards [h.chain,dr] with n hn dn
    exact ⟨A n,hn.take dn.le,rfl⟩
  have exactAt := f.force hp hd g preChain base eq lim
  filter_upwards [exactAt,dr,hB,out,u.eventually (eventually_gt_atTop 0)] with n z dn bn en pn
  have e : B n (r n-1)^2 = A n (r n) := z dn
  rw [en,←Nat.sub_add_cancel pn,pow_succ (2:ℕ),pow_mul] at e
  have reach : Reaches (input p (t n) ^ (2^(H n-1))) (r n-1) :=
    ⟨B n,bn.chain,(Nat.pow_left_injective (by decide : 2 ≠ 0)) e⟩
  exact reach.le.trans (by unfold r;omega)

end AMC.Stabilize
