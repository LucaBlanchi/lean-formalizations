module

public import Proofs.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Query-rate inversion for product distributions and worst-case success. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {a c : ℝ} {S : Traces}

def atRate (S : Traces) (r : ℝ) : Bounds := fun n => S n ⌊r * n⌋₊

theorem threshold (ha : 0 < a) (hc : 0 ≤ c)
    (hpossible : ∀ n : ℕ, ∃ t, a^n ∈ S n t)
    (hr : ∀ r : ℝ,0 ≤ r → Regular (atRate S r))
    (hl : ∀ r : ℝ,0 ≤ r → a ≤ rate (atRate S r) → c ≤ r)
    (hu : ∀ r : ℝ,c < r → a < rate (atRate S r)) :
    Tendsto (fun n => (↑(sInf {t : ℕ | a^n ∈ S n t}) : ℝ)/n) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro l h
    filter_upwards [eventually_gt_atTop 0] with n hn
    let B := {t : ℕ | a^n ∈ S n t}
    let r := (↑(sInf B):ℝ)/n
    have hr' : 0 ≤ r := by unfold r;positivity
    have he : a^n ∈ atRate S r n := by
      unfold atRate r
      rw [div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]
      exact Nat.sInf_mem (show B.Nonempty from hpossible n)
    exact h.trans_le (hl _ hr' (le_csSup (hr r hr').bdd ⟨ha.le,n,hn,he⟩))
  intro u h
  obtain ⟨r,hc',hr'⟩ := exists_between h
  have he := hr r (hc.trans hc'.le)
  filter_upwards [eventually_gt_atTop 0,he.limit.eventually (eventually_gt_nhds (hu r hc'))] with n hn hh
  have hb : a^n < sSup (atRate S r n) := by
    have ht := pow_lt_pow_left₀ hh ha.le hn.ne'
    unfold root at ht
    rwa [Real.rpow_inv_natCast_pow (he.sup_pos n).le hn.ne'] at ht
  obtain ⟨b,hb',hle⟩ := exists_lt_of_lt_csSup (show (atRate S r n).Nonempty from by
    obtain ⟨ρ,_,hρ⟩ := he.base;exact ⟨_,hρ n⟩) hb
  have hmem : ⌊r*n⌋₊ ∈ {t : ℕ | a^n ∈ S n t} := he.down hle.le hb'
  refine lt_of_le_of_lt ?_ hr'
  rw [div_le_iff₀ (by positivity)]
  exact le_trans (Nat.cast_le.mpr (Nat.sInf_le hmem)) (Nat.floor_le (mul_nonneg (hc.trans hc'.le) (by positivity)))

variable {X Y A : Type} [Fintype X] [Nonempty X] [Fintype A] [Fintype Y] [Nonempty Y]
    {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X}

theorem prior_cost (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y) (hp : law p)
    (ha : 0 < a) (ha' : a < 1) :
    Tendsto (meanCost enc R p a) atTop (𝓝 (alberti enc R p a)) := by
  let S : Traces := fun n t => {b | ∃ f, Search enc R n t f ∧ b ≤ payoff p f}
  refine threshold (S:=S) ha (alberti_bounds he ok hp ha ha').1 ?_
    (fun r hr => prior_regular (closed_search enc ok hr) hp)
    (fun r hr => alberti_lower he ok hp ha hr)
    (fun r => alberti_strict he ok hp ha ha')
  intro n
  obtain ⟨f,hf,hh⟩ := exact_search he ok n
  exact ⟨_,f,hf,le_payoff hp fun x => (pow_le_one₀ ha.le ha'.le).trans (hh x).ge⟩

theorem worst_cost (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y)
    (ha : 0 < a) (ha' : a < 1) :
    Tendsto (sureCost enc R a) atTop (𝓝 (maxCost enc R a)) := by
  let U := {c | ∃ p,law p ∧ c = alberti enc R p a}
  have hb : BddAbove U := by
    refine ⟨Fintype.card A,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (alberti_bounds he ok hp ha ha').2.1
  obtain ⟨p,hp⟩ := law_exists X
  have hm : alberti enc R p a ∈ U := ⟨p,hp,rfl⟩
  have hc : 0 ≤ maxCost enc R a := (alberti_bounds he ok hp ha ha').1.trans (le_csSup hb hm)
  let S : Traces := fun n t => {b | ∃ f, Search enc R n t f ∧ ∀ x,b ≤ f x}
  refine threshold (S:=S) ha hc ?_ (fun r hr => worst_regular (closed_search enc ok hr)) ?_ ?_
  · intro n
    obtain ⟨f,hf,hh⟩ := exact_search he ok n
    exact ⟨_,f,hf,fun x => (pow_le_one₀ ha.le ha'.le).trans (hh x).ge⟩
  · intro r hr ht
    refine csSup_le ⟨_,hm⟩ ?_
    rintro _ ⟨q,hq,rfl⟩
    exact alberti_lower he ok hq ha hr (ht.trans (comparison (closed_search enc ok hr) hq))
  intro r h
  obtain ⟨q,hq,hl⟩ := hard (closed_search enc ok (hc.trans h.le))
  exact (alberti_strict he ok hq ha ha' ((le_csSup hb ⟨q,hq,rfl⟩).trans_lt h)).trans_le hl

end DirectProduct
