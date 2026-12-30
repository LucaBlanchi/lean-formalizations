module
public import Proofs.Bands.Price

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {K : Type*} [Group K] {C : Set (K × ℝ)} {x y : K} {a b : ℝ}

inductive Budget : ℕ → K → Prop
  | unit : Budget 0 1
  | comm (x y : K) : Budget 2 ⁅x,y⁆
  | mul {m n : ℕ} {x y : K} : Budget m x → Budget n y → Budget (m+n) (x*y)

variable {m n : ℕ} {z : K}

lemma Budget.inv (h : Budget m x) : Budget m x⁻¹ := by
  induction h with
  | unit => rw [inv_one]; exact .unit
  | comm a b => simpa [commutatorElement_def,mul_assoc] using Budget.comm b a
  | @mul i j _ _ _ _ l r => rw [mul_inv_rev,add_comm]; exact r.mul l

lemma Budget.cj (h : Budget m x) (t : K) : Budget m (t*x*t⁻¹) := by
  induction h with
  | unit => simpa using (Budget.unit (K := K))
  | comm a b =>
    simpa [commutatorElement_def,mul_assoc] using Budget.comm (t*a*t⁻¹) (t*b*t⁻¹)
  | mul _ _ l r =>
    simpa [mul_assoc] using l.mul r

def Gap (n : ℕ) (x y : K) := Budget n (x*y⁻¹)
lemma Gap.symm (h : Gap n x y) : Gap n y x := by
  unfold Gap at *
  simpa using h.inv
lemma Gap.step (h : Gap n x y) (k : Gap m y z) : Gap (n+m) x z := by
  unfold Gap at *
  simpa [mul_assoc] using h.mul k
lemma Gap.after (h : Gap n x y) (t : K) : Gap n (x*t) (y*t) := by
  unfold Gap at *; simpa [mul_assoc]
lemma Gap.before (h : Gap n x y) (t : K) : Gap n (t*x) (t*y) := by
  unfold Gap at *;simpa [mul_assoc] using h.cj t

/-- Each tripling uses three smaller discrepancies and one commutator. -/
theorem geometric (k : ℕ) (a b : K) :
    Gap (3^k-1) ((a*b)^(3^k:ℕ)) (a^(3^k:ℕ) * b^(3^k:ℕ)) := by
  induction k generalizing a b with
  | zero =>
    simp [Gap]
    exact .unit
  | succ k ih =>
    let m : ℕ := 3^k
    have hcub : ∃ u v : K, (a*b)^3 = a^3 * b^3 * ⁅u,v⁆ := by
      refine ⟨b⁻¹*(b⁻¹*(b⁻¹*a⁻¹))*b,b⁻¹*(a⁻¹*b)*b,?_⟩
      rw [commutatorElement_def]
      group
      simp [pow_succ,mul_assoc]
    obtain ⟨u,v,e⟩ := hcub
    have hc : Gap (m-1+2) (⁅u,v⁆^m) 1 := by
      have hh := ih (u*v*u⁻¹) v⁻¹
      rw [conj_pow,inv_pow] at hh
      exact hh.step (show Gap 2 _ 1 by rw [Gap,inv_one,mul_one];exact .comm u (v^m))
    have r := (ih (a^3*b^3) ⁅u,v⁆).step ((hc.before ((a^3*b^3)^m)).step
      (by rw [mul_one];exact ih (a^3) (b^3) : Gap (m-1) (((a^3*b^3)^m)*1) ((a^3)^m * (b^3)^m)))
    rw [← e] at r
    rw [pow_succ' (3 : ℕ)]
    change Gap (3*m-1) ((a*b)^(3*m)) (a^(3*m)*b^(3*m))
    rw [pow_mul,pow_mul,pow_mul]
    convert r using 1
    have : 0 < m := by unfold m; positivity
    change 3*m-1 = m-1 + (m-1+2+(m-1))
    omega

end DiagonalAmalgam.Bands
