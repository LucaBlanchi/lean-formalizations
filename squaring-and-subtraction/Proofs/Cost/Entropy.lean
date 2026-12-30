module

public import Proofs.Cost.Records
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A supporting functional for a normalized sum. At scale zero the
operation becomes maximum. The proof uses the elementary logarithm bound. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

def Support (p q e : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ e ∧ p+q = 1 ∧ ∀ x y : ℕ, 0 < x → 0 < y →
    p*lg x + q*lg y + e ≤ lg (x+y)

def Gate (mul : Bool) (x y t z : ℝ) : Prop :=
  if mul then z = x+y else
    (∀ p q e, Support p q e → p*x + q*y + e*t ≤ z) ∧
    ∃ p q e, Support p q e ∧ p*x + q*y + e*t = z

lemma supporting {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ p q e, Support p q e ∧ p*lg a + q*lg b + e = lg (a+b) := by
  let p : ℝ := a / (↑a+↑b)
  let q : ℝ := b / (↑a+↑b)
  have pa : 0 < p := by unfold p;positivity
  have pb : 0 < q := by unfold q;positivity
  have s : p+q = 1 := by unfold p q; field_simp
  refine ⟨p,q,lg (a+b) - (p*lg a + q*lg b),⟨pa.le,pb.le,?_,s,?_⟩,by ring⟩
  · have u := mul_le_mul_of_nonneg_left (lg_mono ha (Nat.le_add_right a b)) pa.le
    have v := mul_le_mul_of_nonneg_left (lg_mono hb (Nat.le_add_left b a)) pb.le
    linarith [congrArg (fun x => x*lg (a+b)) s]
  intro x y hx hy
  let w : ℝ := x / (↑x+↑y)
  let z : ℝ := y / (↑x+↑y)
  have pw : 0 < w := by unfold w;positivity
  have pz : 0 < z := by unfold z;positivity
  have sz : w+z = 1 := by unfold w z;field_simp
  have tangent {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
      r*(Real.log t - Real.log r) ≤ t-r := by
    have l := Real.log_le_sub_one_of_pos (div_pos ht hr)
    rw [Real.log_div ht.ne' hr.ne'] at l
    exact (mul_le_mul_of_nonneg_left l hr.le).trans_eq (by field_simp)
  have u := tangent pa pw
  have v := tangent pb pz
  unfold p w at u
  unfold q z at v
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)] at u v
  change p * _ ≤ w - p at u
  change q * _ ≤ z - q at v
  simp only [lg,Real.logb,Nat.cast_add]
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  linarith [congrArg (fun t => t*Real.log (↑a+↑b)) s,
    congrArg (fun t => t*Real.log (↑x+↑y)) s]

lemma sum_gate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    Gate false (lg a / 2^t) (lg b / 2^t) (1/2^t) (lg (a+b)/2^t) := by
  change (∀ p q e, Support p q e → _ ≤ _) ∧ ∃ p q e, Support p q e ∧ _ = _
  constructor
  · intro p q e h
    simpa only [← mul_div_assoc,← add_div,mul_one] using
      (show p*(lg a / 2^t) + q*(lg b / 2^t) + e*(1/(2:ℝ)^t) ≤ lg (a+b)/2^t by
        rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,mul_one,← add_div,← add_div]
        exact div_le_div_of_nonneg_right (h.2.2.2.2 a b ha hb) (by positivity))
  obtain ⟨p,q,e,h,eq⟩ := supporting ha hb
  exact ⟨p,q,e,h,by rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,mul_one,← add_div,← add_div,eq]⟩

lemma max_gate (x y : ℝ) : Gate false x y 0 (max x y) := by
  constructor
  · intro p q e h
    have a := mul_le_mul_of_nonneg_left (le_max_left x y) h.1
    have b := mul_le_mul_of_nonneg_left (le_max_right x y) h.2.1
    linarith [congrArg (fun t => t*max x y) h.2.2.2.1]
  rcases le_total x y with l|l
  · exact ⟨0,1,0,⟨le_rfl,by norm_num,le_rfl,by norm_num,fun a b _ hb => by
      simpa using lg_mono hb (Nat.le_add_left b a)⟩,by simp [max_eq_right l]⟩
  exact ⟨1,0,0,⟨by norm_num,le_rfl,le_rfl,by norm_num,fun a b ha _ => by
    simpa using lg_mono ha (Nat.le_add_right a b)⟩,by simp [max_eq_left l]⟩

lemma Gate.unique {mul : Bool} {x y t u v : ℝ}
    (hu : Gate mul x y t u) (hv : Gate mul x y t v) : u = v := by
  cases mul
  · obtain ⟨a,p,q,e,h,s⟩ := hu
    obtain ⟨b,r,k,d,g,j⟩ := hv
    exact le_antisymm (s ▸ b p q e h) (j ▸ a r k d g)
  exact Eq.trans hu (Eq.symm hv)

end AMC.Cost
