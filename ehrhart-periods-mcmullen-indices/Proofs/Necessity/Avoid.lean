module
public import Proofs.Necessity.Linear
public import Mathlib.Order.Interval.Set.Infinite
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} [Fintype ι] {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}

omit [Fintype ι] in
theorem avoid {I : Type} (s : Finset I) (f : I → (ι → ℝ) →ₗ[ℝ] ℝ) (a : I → ℝ)
    (hf : Convex ℝ F) (hn : F.Nonempty) (h : ∀ i ∈ s, ∃ y ∈ F, f i y ≠ a i) :
    ∃ x ∈ F, ∀ i ∈ s, f i x ≠ a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨hn.choose,hn.choose_spec,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨x,hx,e⟩ := ih (fun _ hj => h _ (mem_insert_of_mem hj))
    obtain ⟨y,hy,ne⟩ := h i (mem_insert_self _ _)
    let b (j) := (a j - f j x) / f j (y-x)
    have ext : ¬ Set.Ioo (0:ℝ) 1 ⊆ b '' (↑(insert i t) : Set I) :=
      fun hsub => Set.Ioo_infinite zero_lt_one (((insert i t).finite_toSet.image b).subset hsub)
    obtain ⟨u,hu,off⟩ := Set.not_subset.mp ext
    refine ⟨_,hf.add_smul_sub_mem hx hy (t:=u) ⟨hu.1.le,hu.2.le⟩,?_⟩
    intro j hj he
    rw [map_add,map_smul,smul_eq_mul] at he
    by_cases hz : f j (y-x) = 0
    · rw [hz,mul_zero,add_zero] at he
      rcases mem_insert.mp hj with rfl|hj'
      · rw [map_sub,sub_eq_zero] at hz
        exact ne (hz.trans he)
      exact e _ hj' he
    exact off ⟨j,hj,(div_eq_iff hz).mpr (by linarith only [he])⟩

variable {J : Type} [Fintype J] {V : J → ι → ℝ}

theorem generic (V : J → ι → ℝ) (hf : Convex ℝ F) (hn : F.Nonempty) :
    ∃ x ∈ F, ∀ (T : Finset J), T.Nonempty → (∀ i ∈ T,V i ∈ F) →
      x ∈ convexHull ℝ (V '' (T:Set J)) → dim F ≤ dim (V '' (T:Set J)) := by
  let I := {T : Finset J // T.Nonempty ∧ (∀ i ∈ T,V i ∈ F) ∧ dim (V '' (T:Set J)) < dim F}
  have e (T : I) : ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, ∃ a : ℝ,
      (∀ z ∈ convexHull ℝ (V '' (T.val:Set J)), f z = a) ∧ ∃ y ∈ F, f y ≠ a := by
    obtain ⟨i,hi⟩ := T.property.1
    have hu := Set.mem_image_of_mem V (show i ∈ (T.val : Set J) from hi)
    obtain ⟨f,eq,y,hy,lt⟩ := separate hu (T.property.2.1 i hi) T.property.2.2
    refine ⟨f,f (V i),?_,y,hy,lt.ne'⟩
    exact fun z hz => convexHull_min (t:={z | f z = f (V i)}) (fun z hz => eq z hz)
      (convex_hyperplane f.isLinear _) hz
  choose f a he ex using e
  obtain ⟨x,hx,h⟩ := avoid univ f a hf hn (fun i _ => ex i)
  refine ⟨x,hx,fun T ht sub hh => le_of_not_gt fun lt => ?_⟩
  let i : I := ⟨T,ht,sub,lt⟩
  exact h i (mem_univ _) (he i x hh)

end EhrhartCaps.Nec
