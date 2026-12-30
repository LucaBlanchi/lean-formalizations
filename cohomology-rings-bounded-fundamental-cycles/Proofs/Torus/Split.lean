module
public import Proofs.Torus.Cokernel

@[expose] public noncomputable section
namespace ProductRigidity.Torus
open Function
open scoped Classical

def tailPair (t d : ℤ) : Six := ![0,0,0,0,t,d]

lemma diagonal {u v r s : ℤ} (h : r*(3*u-v)+s*(u-2*v)=1) (z : Six) :
    difference u v (domain h z) = ((adjust u v).trans (codomain h)) (truncate z) := by
  rw [matrix]
  change rows u v (source (3*u-v) (u-2*v) r s z) = target (3*u-v) (u-2*v) r s (shear u v (truncate z))
  funext i
  fin_cases i <;> simp [rows,source,target,shear,truncate] <;> first | ring1 | linear_combination z 3*h

lemma form {u v r s : ℤ} (h : r*(3*u-v)+s*(u-2*v)=1) (t d t' d' : ℤ) :
    pairing (domain h (tailPair t d)) (domain h (tailPair t' d')) =
    10*(u^2+u*v-v^2)*t*t' := by
  change pairing (source (3*u-v) (u-2*v) r s (tailPair t d)) (source (3*u-v) (u-2*v) r s (tailPair t' d')) = _
  simp [pairing,source,tailPair]
  ring

theorem split_proof (k : ℕ) :
    let u := (coeff k).1
    let v := (coeff k).2
    ∃ P Q : Six ≃ₗ[ℤ] Six,
      (∀ z, difference u v (P z) = Q (truncate z)) ∧
      ∀ t d t' d', pairing (P (tailPair t d)) (P (tailPair t' d')) =
        10*11^k*t*t' := by
  have hc := primitive k
  have ha := arithmetic k
  cases h : coeff k with
  | mk u v =>
    rw [h] at hc ha
    obtain ⟨r,s,e⟩ := hc
    exact ⟨domain e, (adjust u v).trans (codomain e), diagonal e,
      fun t d t' d' => (form e t d t' d').trans (by rw [ha.1])⟩

end ProductRigidity.Torus
