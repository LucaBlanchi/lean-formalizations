module

public import Proofs.Recover

@[expose] public section
open Matrix
namespace BoundaryMinors

variable {F I : Type*} [Fintype F] [Fintype I] [DecidableEq I] {n : ℕ}

def pick (s : Fin n → I) : Matrix (Fin n) I ℤ :=
  Matrix.of (fun j i => if s j = i then 1 else 0)

theorem pick_mul (B : Matrix I F ℤ) (s : Fin n → I) (c : F → Option (Fin n)) :
    pick s * (B * paint c) = minor B s c := by
  ext i j
  simp [pick, minor,mul_apply,ite_mul]

/-- The adjugate correction preserves all coordinates modulo q, up to a
common nonzero scalar whose size is controlled by one compressed minor. -/
theorem projection (B : Matrix I F ℤ) (s : Fin n → I)
    (c : F → Option (Fin n)) (x : I → ℤ) (q : ℤ)
    (e : ∀ i, q ∣ (x ᵥ* B) i) :
    ∃ (y z : I → ℤ), y ᵥ* (B * paint c) = 0 ∧ y = (minor B s c).det • x - q • z := by
  choose v hv using e
  have E : x ᵥ* B = q • v := by ext i; exact hv i
  let A := minor B s c
  let z := ((v ᵥ* paint c) ᵥ* A.adjugate) ᵥ* pick s
  refine ⟨A.det • x - q • z,z,?_,rfl⟩
  have k : z ᵥ* (B * paint c) = A.det • (v ᵥ* paint c) := by
    unfold z
    rw [vecMul_vecMul,pick_mul]
    change ((v ᵥ* paint c) ᵥ* A.adjugate) ᵥ* A = _
    rw [vecMul_vecMul,adjugate_mul,vecMul_smul,vecMul_one]
  rw [sub_vecMul,smul_vecMul,smul_vecMul,k,← vecMul_vecMul x,E,smul_vecMul,
    smul_comm A.det q,sub_self]

end BoundaryMinors
