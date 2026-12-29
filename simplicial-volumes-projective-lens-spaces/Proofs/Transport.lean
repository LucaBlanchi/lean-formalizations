module

public import Proofs.Precision

@[expose] public section
namespace CyclicBar

variable {G A : Type*} [Ring A] {z : Formal A G} (φ : A →+* R)

theorem read_uniform {n : ℕ} (h : Degree z n) : Uniform4 (read4 φ z) n := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact h v hv

theorem read_eval (z : Formal A G) (f : Word G → ℤ) :
    eval4 (read4 φ z) (fun w => ↑(f w)) = φ ((z.map (fun v => v.1 * (f v.2 : A))).sum) := by
  induction z with
  | nil => simp [read4]
  | cons v z ih =>
    obtain ⟨p,w⟩ := v
    unfold read4 at ih ⊢
    simp [ih]

variable [Add G]

theorem castRest (f : Word G → ℤ) (w : Word G) :
    (integerRest f w : R) = alt (fun v => ↑(f v)) w := by
  induction w generalizing f with
  | nil => simp [integerRest,alt]
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [integerRest,alt,Int.cast_sub,ih]

theorem castDelta (f : Word G → R) :
    delta4 f = fun w => (integerDelta (fun v => ↑(f v).val) w : R) := by
  funext w
  unfold delta4 integerDelta
  split
  · simp
  simp only [Int.cast_sub,castRest,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem read_cycle (h : Closed z) : Cycle4 (read4 φ z) := by
  intro f
  rw [castDelta,read_eval,h,map_zero]

omit [Add G] in
theorem integral_estimate (z : Formal ℤ G) :
    (units (read4 (Int.castRingHom R) z)).length ≤ intMass z := by
  induction z with
  | nil => exact Nat.zero_le _
  | cons v z ih =>
    obtain ⟨p,w⟩ := v
    by_cases e : p = 0
    · simpa [e,units,read4,intMass, show (0:R) ≠ 1 by decide, show (0:R) ≠ 3 by decide]
        using ih
    have := Int.natAbs_pos.mpr e
    unfold units read4 intMass at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

end CyclicBar
