module

public import AiMath.LittlewoodFiniteCyclotomicReduction

@[expose] public section

namespace AiMath.Littlewood
open Polynomial OdlyzkoPoonen
open scoped Classical

/-- Exhaustive low-degree classification, using the proved bound k≤2φ(k)^2
and a finite, kernel-checked computation. -/
theorem low_totient_orders {k : ℕ} (hk : 0<k) (hφ : k.totient<4) :
    k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=6 := by
  have hb : k≤18 := (order_le_two_totient_sq k).trans (by nlinarith)
  have hf : ∀ j : Fin 19,0<j.val → j.val.totient<4 →
      j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=6 := by decide
  exact hf ⟨k,by omega⟩ hk hφ

theorem low_cyclotomic_four_iff (P : ℤ[X]) :
    HasLowDegreeCyclotomicDivisor 4 P ↔
      cyclotomic 1 ℤ ∣ P ∨ cyclotomic 2 ℤ ∣ P ∨ cyclotomic 3 ℤ ∣ P ∨
        cyclotomic 4 ℤ ∣ P ∨ cyclotomic 6 ℤ ∣ P := by
  constructor
  · rintro ⟨k,hk,hφ,hd⟩
    rcases low_totient_orders hk hφ with rfl | rfl | rfl | rfl | rfl <;> tauto
  · intro h
    rcases h with h | h | h | h | h
    · exact ⟨1,by omega,by decide,h⟩
    · exact ⟨2,by omega,by decide,h⟩
    · exact ⟨3,by omega,by decide,h⟩
    · exact ⟨4,by omega,by decide,h⟩
    · exact ⟨6,by omega,by decide,h⟩

#print axioms low_cyclotomic_four_iff
end AiMath.Littlewood
