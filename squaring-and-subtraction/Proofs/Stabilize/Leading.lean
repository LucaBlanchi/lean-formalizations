module

public import Proofs.Stabilize.Conflict
public import Proofs.FiniteHorizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Clear the rational leading exponent at the cut. Separation below
a tower forces the corresponding integer power into the narrow strip. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Polynomial Simulation

variable {p : ℤ[X]} {t y x X s u : Seq} {L C D : ℕ} {a v : ℝ} {S : ℕ → Prop}

lemma no_undershoot (hd : 0 < D) (pos : ∀ᶠ n in F, 0 < y n)
    (len : ∀ᶠ n in F, length (y n) ≤ t n+C)
    (lim : Lim (raw y t) D) :
    ∀ᶠ n in F, tower (t n)^D ≤ y n := by
  obtain ⟨ε,he,h⟩ := forbidden (show 1 < 2^D from one_lt_pow₀ (by decide) hd.ne') C
  have b : (0:ℝ) < D := by positivity
  filter_upwards [pos,len,lim.eventually (lt_mem_nhds b),
    lim.eventually (lt_mem_nhds (sub_lt_self (D:ℝ) he))] with n hn ln pn rn
  have hy : 1 < y n := by
    by_contra! e
    have := show y n = 1 by omega
    simp [raw,this] at pn
  have ls := stable_upper (y n) 0
  simp at ls
  by_contra! hu
  rw [tower,←pow_mul,mul_comm,pow_mul] at hu
  have z := h (t n) (y n) hy (ls.trans ln) hu
  rw [lg_pow,lg_two,mul_one] at z
  exact rn.not_ge z

lemma power_short (h : ∀ᶠ n in F, Reaches (X n) (t n+L)) (k : ℕ) :
    ∃ B, ∀ᶠ n in F, length (X n^k) ≤ t n+B := by
  obtain ⟨K,f⟩ := Fast.id.pow k
  refine ⟨L+K,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨a,ha,e⟩ := hn
  obtain ⟨b,l,_,hl,hb,_,z⟩ := f ha le_rfl
  have r : Reaches (X n^k) l := ⟨b,hb,by rw [z,e]⟩
  exact r.le.trans (hl.trans_eq (add_assoc _ _ _))

lemma clear_ratio (h : Ratio a) (L C : ℕ) :
    ∃ A B : ℕ, 0 < B ∧ a * (B * (2:ℝ)^C) = A * (2:ℝ)^L := by
  obtain ⟨k,l,p,e⟩ := h
  refine ⟨k*2^C,l*2^L,by positivity,?_⟩
  push_cast
  rw [←e];ring

lemma Fit.force (f : Fit (cut t L) (raw X (cut t L)) v x s S a u)
    (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (h : ∀ᶠ n in F, Reaches (X n) (t n+L))
    (base : Lim (raw X (cut t L)) v)
    (out : ∀ᶠ n in F, raw x s n = lg (input p (t n))/2^(t n+C))
    (lim : Lim (raw x s) (p.natDegree / (2:ℝ)^C)) :
    ∀ᶠ n in F, S n := by
  obtain ⟨A,B,hB,e⟩ := clear_ratio f.ratio L C
  let y := fun n => X n ^ A
  have yp : ∀ᶠ n in F, 0 < y n := by
    filter_upwards [h] with n hn
    obtain ⟨a,ha,z⟩ := hn
    exact pow_pos ((ha.pos le_rfl).trans_eq z) _
  obtain ⟨K,len⟩ := power_short h A
  have eqY : ∀ n, a * raw X (cut t L) n * (↑B * (2:ℝ)^C) = raw y t n := by
    intro n
    unfold raw y cut
    rw [lg_pow,pow_add,show a * (lg (X n)/(2^t n * 2^L)) * (↑B * (2:ℝ)^C) =
      a * (↑B * (2:ℝ)^C) * (lg (X n)/(2^t n * 2^L)) by ring,e]
    field_simp
  have limY : Lim (raw y t) (p^B).natDegree := by
    have z := (base.const_mul a).mul_const (↑B * (2:ℝ)^C)
    rw [tendsto_nhds_unique f.limit lim] at z
    rw [natDegree_pow,Nat.cast_mul]
    rw [show (p.natDegree:ℝ)/2^C * (↑B * (2:ℝ)^C) = B * (p.natDegree:ℝ) by field_simp] at z
    exact z.congr' (Eventually.of_forall eqY)
  have deg : 0 < (p^B).natDegree := by rw [natDegree_pow];positivity
  have lo := no_undershoot deg yp len limY
  have eq : ∀ᶠ n in F, (raw x s n - a*raw X (cut t L) n) * ↑(B*2^C:ℕ) =
      (lg (input (p^B) (t n))-lg (y n))/2^t n := by
    filter_upwards [out,g.eventually (powers_input hp hd)] with n en hn
    push_cast
    rw [sub_mul,eqY,en,hn,lg_pow,pow_add]
    unfold raw
    field_simp
  rcases split_event (fun n => a*raw X (cut t L) n = raw x s n) with same|ne
  · exact (same.and f.exactAt).mono fun _ z => z.2 z.1
  have hi : ∀ᶠ n in F, y n < input (p^B) (t n) := by
    filter_upwards [ne,f.lower,eq,g.eventually (poly_bounds (hp.pow B) deg)] with n en ln r b
    have strict := mul_pos (sub_pos.mpr (lt_of_le_of_ne ln en))
      (by positivity : 0 < (↑(B*2^C:ℕ):ℝ))
    rw [r] at strict
    rw [lt_div_iff₀ (by positivity),zero_mul] at strict
    have le := sub_pos.mp strict
    by_contra! hu
    exact le.not_ge (lg_mono (by unfold input;have := b.1;omega) hu)
  exact (conflict_strip (hp.pow _) deg g len lo hi (by positivity : 0 < B*2^C) f eq).elim

end AMC.Stabilize
