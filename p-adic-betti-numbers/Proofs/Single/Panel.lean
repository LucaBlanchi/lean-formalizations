module

public import Proofs.Single.Low

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I : Type} [Group Q] [Field K]

structure Panel (Q X I : Type) [Group Q] where
  top : Slice Q
  side : I → Slice Q
  place : X → Q
  main : ∀ x y, x ≠ y → clash top top ((place x)⁻¹ * place y)
  mix : ∀ x i, clash top (side i) (place x)⁻¹
  apart : ∀ i j, i ≠ j → clash (side i) (side j) 1 ∨ clash (side j) (side i) 1

abbrev Digits (p r : ℕ) := Fin (2*r+1) × Fin (p-1)
abbrev Aux (p r : ℕ) := Layer p (2*r+1)

def device {p r : ℕ} [Fact p.Prime] (f : X ↪ Fin (p^(r+1))) :
    Panel (Aux p r) X (Digits p r) where
  top := high p _ r
  side i := low p _ i.1.val i.2.val
  place x := Heis.X (f x).val
  main x y h := high_clash (by omega) (f.injective.ne h)
  mix _ _ := high_low _ _ _ _
  apart i j h := by
    have hu := i.2.isLt
    have hv := j.2.isLt
    by_cases hc : i.1.val > j.1.val ∨ i.2.val ≠ j.2.val
    · exact Or.inl (low_low (by omega) (by omega) hc)
    exact Or.inr (low_low (by omega) (by omega) (Or.inl (by
      by_contra hn
      exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))))

namespace Panel
variable (P : Panel Q X I) [Fintype Q]

def aux (K : Type) [Field K] (P : Panel Q X I) : Option I → End K (Q → K)
  | none => mean K ⊤
  | some i => Slice.cut K (P.side i)

abbrev Cell (P : Panel Q X I) (K : Type) [Field K] := (Slice.cut K P.top).range
abbrev Bit (P : Panel Q X I) (K : Type) [Field K] (i : Option I) := (aux K P i).range

theorem rot_fixed (a : Q) (f : Q → K) : rot K a (mean K ⊤ f) = mean K ⊤ f :=
  funext fun _ => fixed_mean _ _ _ a trivial

theorem mean_rot (a : Q) (f : Q → K) : mean K ⊤ (rot K a f) = mean K ⊤ f := by
  apply sub_eq_zero.mp
  apply dot_zero
  intro g
  simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr ((dot_mean _ _ _).trans ((dot_rot _ _ _).trans
    (by rw [rot_fixed,← dot_mean]; rfl)))

variable [NeZero (Nat.card Q : K)]

theorem kill_mean (a : Slice Q) (f : Q → K) : mean K ⊤ (Slice.cut K a f) = 0 := by
  rw [← mean_nested (show a.coarse ≤ ⊤ from le_top),a.coarse_zero,map_zero]

theorem aux_aux (i j : Option I) (f : Q → K) :
    aux K P i (aux K P j f) = if i=j then aux K P j f else 0 := by
  cases i <;> cases j
  · simp [aux,mean_fixed (fixed_mean _ _)]
  · simp [aux,kill_mean]
  · simp only [aux,reduceCtorEq,↓reduceIte]
    exact Slice.cut_in _ _ (fixed_mono le_top (fixed_mean _ _))
  rename_i i j
  by_cases h : i = j
  · subst j; simp [aux,Slice.cut_cut]
  simp only [aux,Option.some.injEq,h,↓reduceIte]
  rcases P.apart i j h with hh|hh
  · simpa using clash_zero hh f
  simpa using clash_reverse hh f

end Panel
end PadicBetti.Single
