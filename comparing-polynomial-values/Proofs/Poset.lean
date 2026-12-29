module

public import Proofs.Scalar
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Nth

/-! A single assignment of powers realizes exactly the linear extensions
of a finite partial order, even after restriction to an arbitrary sublist. -/
@[expose] public noncomputable section
namespace PolyPowers
open Finset

theorem poset {α : Type*} [Fintype α] [PartialOrder α] :
    ∃ a : α → ℕ, Function.Injective a ∧ (∀ x, 0 < a x) ∧
      ∀ m : ℕ, ∀ z : ℕ → α, Unbounded (a ∘ z) m ↔
        ∀ j < m, ∀ i < j, ¬ z j ≤ z i := by
  classical
  let e := Fintype.equivFin α
  let p := fun x => Nat.nth Nat.Prime (e x)
  have pr (x : α) : Nat.Prime (p x) :=
    Nat.nth_mem_of_infinite (p:=Nat.Prime) Nat.infinite_setOfPred_prime (e x)
  have inj : Function.Injective p := fun _ _ h =>
    e.injective (Fin.ext (Nat.nth_injective (p:=Nat.Prime) Nat.infinite_setOfPred_prime h))
  let s := fun x => univ.filter (fun y : α => ¬ y ≤ x)
  let a := fun x => ∏ y ∈ s x, p y
  have pos (x : α) : 0 < a x := prod_pos fun y _ => (pr y).pos
  have mul {x y : α} (hy : x ≤ y) : a y ∣ a x := by
    refine prod_dvd_prod_of_subset _ _ _ (fun z hz => ?_)
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hz).2 (h.trans hy)⟩
  have dvd {x y : α} (hy : ¬ x ≤ y) : p x ∣ a y :=
    dvd_prod_of_mem p (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have cop (x : α) : ¬ p x ∣ a x := by
    have H (t : Finset α) (ht : x ∉ t) : ¬ p x ∣ ∏ y ∈ t, p y := by
      induction t using Finset.induction_on with
      | empty => simpa using (pr x).ne_one
      | @insert y t hy ih =>
        rw [prod_insert hy, (pr x).dvd_mul]
        simp only [mem_insert,not_or] at ht
        exact not_or.mpr ⟨fun h => ht.1 (inj (((Nat.dvd_prime (pr y)).mp h).resolve_left
          (pr x).ne_one)),ih ht.2⟩
    exact H _ (by simp [s])
  have refl {x y : α} (h : a y ∣ a x) : x ≤ y := by
    by_contra hn
    exact cop x ((dvd hn).trans h)
  refine ⟨a,fun x y h => le_antisymm (refl (dvd_of_eq h.symm)) (refl (dvd_of_eq h)),
    pos,?_⟩
  intro m z
  by_cases hm : 0 < m
  · rw [←order_iff (a:=a ∘ z) hm (fun j _ => pos (z j))]
    constructor
    · intro ok j hj i hi bad
      obtain ⟨c,hc⟩ := mul bad
      have prev : a (z i) ∈ Generated (a ∘ z) j :=
        AddSubmonoid.subset_closure ⟨i,hi,rfl⟩
      apply ok j (by omega) hj
      change a (z j) ∈ _
      rw [hc,mul_comm,←smul_eq_mul]
      exact AddSubmonoid.nsmul_mem _ prev c
    · intro ok j _ hj bad
      apply cop (z j)
      apply AddSubmonoid.closure_induction (motive:= fun n _ => p (z j) ∣ n) _ (dvd_zero _)
        (fun _ _ _ _ => dvd_add) bad
      rintro _ ⟨i,hi,rfl⟩
      exact dvd (ok j hj i hi)
  have : m = 0 := by omega
  simp [Unbounded,this]
  exact ⟨1,by decide⟩
end PolyPowers
