module

public import Proofs.Array
public import Proofs.Resolution

@[expose] public noncomputable section

namespace SoficEntropy.System

open Classical Finset

variable {X Y B W E P : Type} [Fintype W]

def array (S : System X Y B W) (H₂ : Bits Y →ₗ[F] Bits E)
    (I : Finset Y) (J : Finset W) (T : Finset P) (b : P → S.V) :
    (P → Bits Y × Bits W) →ₗ[F] Bits (P × Rows X E I J) :=
  LinearMap.pi fun r =>
    let base := if r.1 ∈ T then (b r.1).val else S.star+(b r.1).val
    (LinearMap.proj r.2).comp ((S.rows H₂ I J base).comp (LinearMap.proj r.1))

def records (X E : Type) {I : Finset Y} {J : Finset W} (a : P → Bits I × Bits J) :
    Bits (P × Rows X E I J) := fun r => rhs X E (a r.1) r.2

def optimal (S : System X Y B W) (I : Finset Y) (J : Finset W) : Prop :=
  ∀ b : S.V, ∀ a : Bits I × Bits J,
    S.completions I J b.val a = 2 ^ S.rank ∧ S.completions I J (S.star+b.val) a = 1

variable [Fintype X] [Fintype P]
variable {S : System X Y B W} {H₂ : Bits Y →ₗ[F] Bits E}
  {I : Finset Y} {J : Finset W}

/-- Formula (5). P can be any set of copy-layer pairs, and T is the
subset using type zero. No independence assumption on the records. -/
theorem product_count (ho : S.optimal I J) (h : LinearMap.ker H₂ = S.Z)
    (T : Finset P) (b : P → S.V) (a : P → Bits I × Bits J) :
    Nat.card {v // S.array H₂ I J T b v = records X E a} = 2^(S.rank * T.card) := by
  let c (i : P) := if i ∈ T then (b i).val else S.star+(b i).val
  let R (i : P) (y : Bits Y × Bits W) := S.rows H₂ I J (c i) y = rhs X E (a i)
  let e : {v // S.array H₂ I J T b v = records X E a} ≃ ((i : P) → {y // R i y}) :=
    (Equiv.subtypeEquiv (p:=fun v => S.array H₂ I J T b v = records X E a) (q:=fun v => ∀ i, R i (v i)) (Equiv.refl _) (by
      intro v
      exact ⟨fun h i => funext (fun r => congrFun h (i,r)),
        fun h => funext (fun r => congrFun (h r.1) r.2)⟩)).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e,Nat.card_pi]
  have he (i : P) : Nat.card {y // R i y} = if i ∈ T then 2 ^ S.rank else 1 := by
    unfold R c
    rw [S.count_rows _ _ _ h]
    split
    · exact (ho _ _).1
    · exact (ho _ _).2
  simp only [he]
  rw [Finset.prod_ite]
  simp [pow_mul]

variable [Fintype Y]

lemma array_dim (ho : S.optimal I J) (h : LinearMap.ker H₂ = S.Z)
    (T : Finset P) (b : P → S.V) :
    Module.finrank F (LinearMap.ker (S.array H₂ I J T b)) = S.rank * T.card := by
  have he := product_count ho h T b (fun _ => (0,0))
  have hr : records X E (fun _ : P => ((0 : Bits I),(0 : Bits J))) = 0 := by
    funext r
    rcases r with ⟨i,r|r|r|r⟩ <;> rfl
  rw [hr,cardinal_fiber _ (LinearMap.range (S.array H₂ I J T b)).zero_mem] at he
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) he

end SoficEntropy.System
