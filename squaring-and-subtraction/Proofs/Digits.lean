module

public import Proofs.Borrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Adjoining a long squaring run to the simulated ring. -/
@[expose] public section
noncomputable section
namespace AMC.Simulation
open Finset
open scoped Classical

variable {I : Type} {r M u v : I → ℕ} {x y w : I → ℤ} {R : Subring (I → ℤ)}


theorem power_le (_h : ∀ i,2 ≤ M i) (u : I → ℕ) : M ≤ tall M u := by
  intro i;exact Nat.le_self_pow (by positivity) _

theorem digit (hr : Regular r M R) (ha : x∈R)
    (hy : Form R (lift (tall M u)) y) (hi : ∀ a ∈ R, Ready R M u (mag (y+a))) :
    Ready R M u (mag (x + lift (tall M u)*y)) := by
  let X := tall M u
  obtain ⟨d,hd⟩ := large_enough hr ha
  have hc : Ready R M u (mag y) := by simpa using hi _ R.zero_mem
  have h₁ : Ready R M u (fun i => mag x i + X i*mag y i) :=
    (Ready.old ha).add (Ready.tower.mul hc)
  have h₂ : Ready R M u (fun i => X i*(mag y i-1)) := Ready.tower.mul (partial_minus hi)
  filter_upwards [h₁,h₂,Filter.eventually_ge_atTop d] with k hp hq hk
  let V := baseAt M u k
  let G := rest M u k
  have hv : lift V ∈ R := capped hr _ _
  obtain ⟨w,hw,he⟩ := (Form.next ha hy).subst hv
  let a := mag (lift V - lift (mag x))
  have hf : Cheap R X G a := Cheap.old (R.sub_mem hv (hr.abs ha))
  have hg : Cheap R X G G := Cheap.forward fun _ _ _ _ h => h
  let p (i : I) := mag x i+X i*mag y i
  let q (i : I) := G i+a i+X i*(mag y i-1)
  let m := mag (x + lift X*y)
  have hq' : Cheap R X G q :=
    (hg.combine hf (w:=fun i => G i+a i) (fun _ => .inr (.inr (.inl rfl)))).combine hq
      (fun _ => .inr (.inr (.inl rfl)))
  have hb : Cheap R X G (fun i => if m i=p i then p i else q i) :=
    hp.combine hq' (by intro i;split <;> simp [p,X])
  apply (Cheap.old hw).combine hb
  intro i
  by_cases e : u i ≤ k
  · left;unfold mag;rw [he i (by simp [lift,V,baseAt,tall,min_eq_left e])]
  right;left
  have hV : V i=M i^(2^k) := by simp [V,baseAt,min_eq_right (by omega : k ≤ u i)]
  have he₁ : mag x i ≤ V i := by
    rw [hV]
    exact (hd i).trans (Nat.pow_le_pow_right (by have := hr.large i;omega)
      (Nat.pow_le_pow_right (by decide) hk))
  have he₂ : V i ≤ X i := by
    rw [hV]
    exact Nat.pow_le_pow_right (by have := hr.large i;omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have ha' : a i = V i - mag x i := by
    change (↑(V i)-(mag x i : ℤ)).natAbs = _
    rw [←Nat.cast_sub he₁,Int.natAbs_natCast]
  rcases nat_digit (x i) (y i) (X i) (V i) he₁ he₂ with hh|hh
  · have hh' : m i=p i := hh
    rw [ite_eq_left hh'];exact hh'
  · split
    · assumption
    unfold q;rw [ha'];exact hh

theorem Form.cost (hr : Regular r M R) (hx : Form R (lift (tall M u)) x) :
    Ready R M u (mag x) := by
  suffices ∀ a ∈ R, Ready R M u (mag (x+a)) by simpa using this _ R.zero_mem
  induction hx with
  | zero => intro a ha;rw [zero_add];exact Ready.old ha
  | @next c b hc hb ih =>
    intro a ha;rw [add_right_comm]
    exact digit hr (R.add_mem hc ha) hb ih

theorem extend (hr : Regular r M R) (u : I → ℕ) :
    ∃ T : Subring (I → ℤ), R ≤ T ∧ Regular (r+u) (tall M u) T := by
  let X := lift (tall M u)
  have he : R ≤ extended R X := fun _ h => Form.old h
  refine ⟨_,he,fun i => (hr.large i).trans (power_le hr.large u i),?_,
    fun z hz => he (hr.masks z hz),fun _ h => Form.size hr h (power_le hr.large _),
    hr.cost.ready (fun _ => capped hr u _) (fun _ h => Form.cost hr h)⟩
  show Form R X X
  simpa using (Form.next (X:=X) R.zero_mem (Form.old R.one_mem))

end AMC.Simulation
