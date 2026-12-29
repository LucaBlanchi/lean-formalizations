module

public import Proofs.Digits

@[expose] public noncomputable section

open Finset Polynomial
namespace PolyPowers

variable {n D : ℕ}

def radix (D : ℕ) := 4*D+1

def decode (v : Fin n → Fin (radix D)) (i : Fin n) : ℤ := 2*(D : ℤ) - (v i).val

def panel (D : ℕ) (F : (Fin n → ℤ) → ℤ) :=
  block (code (radix D)) (fun v : Fin n → Fin (radix D) => F (decode v))

def centre (n D : ℕ) : Fin n → Fin (radix D) := fun _ => ⟨2*D,by unfold radix; omega⟩

lemma digit (v : Fin n → Fin (radix D)) (u x : Fin n → Fin D)
    (bounds : ∀ i, 0 ≤ decode v i ∧ decode v i < D) :
    ∃ r : Fin n → Fin (radix D),
      code (radix D) x + code (radix D) r = code (radix D) u + code (radix D) v ∧
      decode r = asInt x + (decode v - asInt u) := by
  let r (i : Fin n) : Fin (radix D) := ⟨(u i).val + (v i).val - (x i).val,by
    obtain ⟨l,h⟩ := bounds i
    unfold decode at l h
    unfold radix; omega⟩
  have eq (i : Fin n) : (x i).val + (r i).val = (u i).val + (v i).val := by
    obtain ⟨l,h⟩ := bounds i
    unfold decode at l h
    simp only [r]; omega
  refine ⟨r,code_change _ _ _ _ eq,?_⟩
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,decode,asInt]
  have := eq i
  omega

lemma shift_panel (F : (Fin n → ℤ) → ℤ) (w : Fin D → ℤ)
    (u : Fin n → Fin D) (v : Fin n → Fin (radix D))
    (bounds : ∀ i, 0 ≤ decode v i ∧ decode v i < D) :
    (block (code (radix D)) (product n w) * panel D F).coeff
        (code (radix D) u + code (radix D) v) =
      avg (product n w) (fun x => F (asInt x + (decode v - asInt u))) := by
  rw [block_mul]
  congr 1
  funext x
  obtain ⟨r,e,h⟩ := digit v u x bounds
  rw [← e,ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left,panel,
    block_coeff (code_inj le_rfl (show 0 < radix D by unfold radix; omega)),h]

lemma fail {F : (Fin n → ℤ) → ℤ} {w : Fin D → ℤ} (d : 0 < D)
    (h : avg (product n w) (fun x => F (asInt x)) < 0) :
    (block (code (radix D)) (product n w) * panel D F).coeff
      (code (radix D) (centre n D)) < 0 := by
  let u := fun _ : Fin n => (⟨0,d⟩ : Fin D)
  have hc : decode (centre n D) = 0 := by ext; simp [decode,centre]
  have e : code (radix D) u = 0 := by simp [code,u]
  have t := shift_panel F w u (centre n D) (by intro i; rw [hc]; simp [d])
  rw [hc,e,zero_add,show asInt u = 0 by ext; simp [asInt,u],sub_zero] at t
  simp only [add_zero] at t
  rwa [t]

lemma pass {F : (Fin n → ℤ) → ℤ} {w : Fin D → ℤ} (hw : ∀ i, 0 ≤ w i)
    (cut : ∀ v, F v < 0 → ∀ i, 0 ≤ v i ∧ v i < D)
    (h : ∀ r, 0 ≤ avg (product n w) (fun x => F (asInt x + r))) :
    Pos (block (code (radix D)) (product n w) * panel D F) := by
  intro k
  by_cases e : ∃ u : Fin n → Fin D,
      code (radix D) u ≤ k ∧ (panel D F).coeff (k-code (radix D) u) < 0
  · obtain ⟨u,hu,neg⟩ := e
    unfold panel at neg
    obtain ⟨v,vk,t⟩ := block_neg (code_inj le_rfl (show 0 < radix D by unfold radix; omega)) neg
    rw [show k = code (radix D) u + code (radix D) v by omega,shift_panel _ _ _ _ (cut _ t)]
    exact h _
  push Not at e
  rw [block_mul]
  apply sum_nonneg
  intro x _
  refine mul_nonneg (product_nonneg hw x) ?_
  dsimp
  split
  · exact e _ (by assumption)
  exact le_rfl

end PolyPowers
