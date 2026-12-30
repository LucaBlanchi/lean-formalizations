module

public import Proofs.Stabilize.Digits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Freeze the grid refinement and the first differing digit. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Set Topology Polynomial

variable {p : ℤ[X]} {t y : Seq} {C j : ℕ}

lemma grid (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (len : ∀ᶠ n in F, length (y n) ≤ t n+C)
    (lo : ∀ᶠ n in F, tower (t n)^p.natDegree ≤ y n)
    (hi : ∀ᶠ n in F, y n < input p (t n)) :
    ∃ j, ∀ᶠ n in F, Grid (t n) (y n) j := by
  obtain ⟨J,b⟩ := grid_bound hd C
  have ex : ∀ᶠ n in F, ∃ j ∈ Iic J, Grid (t n) (y n) j := by
    filter_upwards [g.eventually b,g.eventually (poly_bounds hp hd),len,lo,hi]
      with n h hn le l u
    exact h _ le (by omega) (by omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ u.le) hn.2.2.2)
  obtain ⟨j,_,e⟩ := finite_pick (finite_Iic J) (P:=fun j n => Grid (t n) (y n) j) ex
  exact ⟨j,e⟩

def refined (t : Seq) (j : ℕ) : Seq := fun n => tower (t n-j)

lemma refined_large (g : Large t) (j : ℕ) : Large (refined t j) := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [g.eventually (eventually_ge_atTop (j+k))] with n hn
  exact (show k ≤ t n-j by omega).trans (tower_strict.id_le _)

lemma refined_square (t : Seq) (j n : ℕ) (h : j < t n) :
    refined t j n = refined t (j+1) n ^ 2 := by
  unfold refined
  conv_lhs => rw [show t n-j = t n-(j+1)+1 by omega,tower_add]
  rfl

lemma refine_digits (hp : p.Monic) (hd : 0 < p.natDegree) (g : Large t)
    (gr : ∀ᶠ n in F, Grid (t n) (y n) j)
    (lo : ∀ᶠ n in F, tower (t n)^p.natDegree ≤ y n)
    (hi : ∀ᶠ n in F, y n < input p (t n)) :
    ∃ b < p.natDegree * 2^j, ∃ c : ℕ, 0 < c ∧ ∃ W : ℕ, ∀ᶠ n in F,
      |(input p (t n) : ℤ) - y n - c*(refined t j n:ℤ)^b| * refined t j n ≤
        2*((W:ℤ) + refined t (j+1) n)*(refined t j n:ℤ)^b := by
  let P := expand ℤ (2^j) p
  let W := weight P
  have mon : P.Monic := hp.expand (by positivity)
  have deg : P.natDegree = p.natDegree * 2^j := natDegree_expand _ _
  let good := fun (b c n : ℕ) => 0 < c ∧
    |(input p (t n) : ℤ) - y n - c*(refined t j n:ℤ)^b| * refined t j n ≤
        2*((W:ℤ) + refined t (j+1) n)*(refined t j n:ℤ)^b
  have all : ∀ᶠ n in F, ∃ b ∈ Iio P.natDegree, ∃ c ∈ Iic W, good b c n := by
    filter_upwards [g.eventually (poly_bounds hp hd),gr,lo,hi,
      (refined_large g (j+1)).eventually (eventually_ge_atTop (W+10))] with n hn gn ln un big
    obtain ⟨l,q,pos,ub,ev⟩ := gn
    have pow : (refined t j n:ℤ)^(2^j) = tower (t n) := by
      unfold refined
      rw [←Nat.cast_pow,←tower_add,Nat.sub_add_cancel (by omega : j ≤ t n)]
    have eq : P.eval (refined t j n:ℤ) = input p (t n) := by
      unfold P input
      rw [expand_eval,pow,Int.toNat_of_nonneg hn.1.le]
    have eq' : (refined t j n:ℤ)^P.natDegree = (tower (t n):ℤ)^p.natDegree := by
      rw [deg,mul_comm,pow_mul,pow]
    have e : q.eval (refined t j n:ℤ) = y n := ev
    have u : q.eval 1 ≤ refined t (j+1) n := by
      unfold refined
      rw [←Nat.sub_sub];exact ub
    have b : 4*(weight P + refined t (j+1) n)+2 < refined t j n := by
      rw [refined_square t j n l]
      change W+10 ≤ _ at big
      unfold W at big
      nlinarith
    obtain ⟨i,ii,c,cc,a,r⟩ := digits mon (by rw [deg];positivity) pos u b
      (by rw [e,eq'];exact_mod_cast ln) (by rw [eq,e];exact_mod_cast un)
    rw [eq,e] at r
    exact ⟨i,ii,c,cc,a,r⟩
  obtain ⟨b,hb,h⟩ := finite_pick (finite_Iio P.natDegree)
    (P:=fun b n => ∃ c ∈ Iic W, good b c n) all
  obtain ⟨c,_,e⟩ := finite_pick (finite_Iic W) (P:=fun c n => good b c n) h
  exact ⟨b,by rw [←deg];exact hb,c,e.exists.choose_spec.1,W,e.mono fun _ z => z.2⟩

end AMC.Stabilize
