module

public import Proofs.Cost.Borrow
import Mathlib.Tactic.Positivity

/-! A quantitative monic rejection theorem, using only elementary
inequalities. The test height is chosen from an arbitrary large finite set. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Polynomial Finset

def spacing (C : ℕ) := required C (3*budget C) (C+2)+C+2
def limit (C : ℕ) := samples C (spacing C)

variable {a C t : ℕ} {u b : ℕ → ℕ} {p : ℤ[X]} {w : Word}

lemma power_cut (h : Trial p C t u w) (sh : Shadow u b (t+C) (a+C))
    (hp : p.Monic) (hd : 0 < p.natDegree)
    (hb : b (t+C) = tower t^p.natDegree)
    (ht : a+spacing C ≤ t) (hw : 2*weight p+4 ≤ t) :
    PositiveCoeffs p := by
  have ha := h.chain
  obtain ⟨ep,_,close,_⟩ := ratio_bounds hp hd h.height
  rw [← h.eval,← hb] at close
  have few : (exceptional u (t+C)).card ≤ budget C := h.few
  obtain ⟨S,hS,hq⟩ := ha.marked
  unfold spacing at ht
  obtain ⟨d,c,lo,hi,gap,none⟩ := quiet_gap
    (show required C (3*budget C) (C+2) + (a+C) ≤ t+C by omega) S (by omega)
  have qc := hq d c (by omega) none
  let M := (high u d)^(2^(t+C-c))
  have p' := high_two u d
  have hh : high u d ≤ M := Nat.le_self_pow (by positivity) _
  have tl : tower t ≤ b (t+C) := by rw [hb]; exact Nat.le_self_pow hd.ne' _
  have hpow : (M^2)^(2^(t+C-c)) < b (t+C) := by
    refine lt_of_lt_of_le ?_ tl
    refine lt_of_le_of_lt ?_ (tower_strict (show d+(t+C-c)+1+(t+C-c) < t by omega))
    rw [tower_add,tower_add,tower_add]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (ha.size (by omega : d ≤ t+C)) _) _) _
  have highcut (i : ℕ) (hi' : i ≤ c) : u i ≤ tower (t-2) :=
    ((le_high le_rfl).trans (ha.size (by omega : i ≤ t+C))).trans (tower_mono (by omega))
  obtain ⟨i,hi',hu,pi,_⟩ := sh.anchor (by omega : a+C ≤ c)
    (by have : 0 < M := by omega
        positivity : 0 < M^2) highcut hpow
    (by rw [hb]; exact (show PowerTwo (tower t) from ⟨_,rfl⟩).pow _) close
  have ml : 2*M ≤ M^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have di : d < i := by
    by_contra! hle
    have := le_high (a:=u) hle
    omega
  obtain ⟨pc,le⟩ := qc.propagate di.le hi' pi
  have ew : 2*(weight p+1) ≤ tower (t-2) :=
    (show 2*(weight p+1) ≤ t-2 by omega).trans (tower_strict.id_le _)
  have eb : 2*(weight p+1)*u c ≤ tower t := by
    refine (Nat.mul_le_mul ew (highcut _ le_rfl)).trans ?_
    rw [←sq,show tower (t-2)^2 = tower (t-2+1) by rw [tower_add];rfl]
    exact tower_mono (by omega)
  apply thin_positive (qc.thin (by omega)) pc (show PowerTwo (tower t) from ⟨_,rfl⟩)
    (show 2*M < u c by omega) (by omega) eb
  rw [h.eval,input,Int.toNat_of_nonneg ep.le]

lemma quantitative_reject (hp : p.Monic) (hd : 0 < p.natDegree)
    (neg : ¬PositiveCoeffs p) (C : ℕ) (S : Finset ℕ)
    (big : ∀ t ∈ S, 2*weight p+4 ≤ t) (num : limit C < S.card) :
    ∃ t ∈ S, t+C < length (input p t) := by
  by_contra! e
  obtain ⟨a,_,t,ht,g,u,w,b,tr,sh,hb⟩ := count_trials hp hd (C:=C)
    (S:=S) (fun i hi => ⟨by have := big i hi;omega,e i hi⟩)
    (by unfold spacing;omega : C+2 ≤ spacing C) num
  exact neg (power_cut tr sh hp hd hb g (big t ht))

end AMC.Cost
