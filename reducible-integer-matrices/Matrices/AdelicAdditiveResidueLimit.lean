module

public import Matrices.AdelicAdditiveCongruence

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter
open scoped Classical Topology
noncomputable section

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]

theorem finiteLevel_limit (f : ℕ+ → FiniteAdd K)
    (h : ∀ i j : ℕ+, f (i*j) - f i ∈ finiteLevel K i) :
    ∃ x : FiniteAdd K, ∀ i, x - f i ∈ finiteLevel K i := by
  let S (i : ℕ+) := {x | x - f i ∈ finiteLevel K i}
  have hm (i j) : S (i*j) ⊆ S i := by
    intro x hx
    change x - f i ∈ finiteLevel K i
    rw [← sub_add_sub_cancel x (f (i*j)) (f i)]
    exact (finiteLevel K i).add_mem (finiteLevel_mul_le i j hx) (h i j)
  have hc (i) : IsCompact (S i) := by
    have he : S i = (fun x => x + f i) '' (finiteLevel K i : Set (FiniteAdd K)) := by
      ext x
      exact ⟨fun hx => ⟨x-f i,hx,sub_add_cancel _ _⟩,by
        rintro ⟨z,hz,rfl⟩
        change z + f i - f i ∈ finiteLevel K i
        simpa⟩
    rw [he]
    exact (finiteLevel_compact K i).image (continuous_id.add continuous_const)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun i j => ⟨i*j,hm i j,by rw [mul_comm];exact hm j i⟩)
    (fun i => ⟨f i,by simp [S]⟩) hc (fun i => (hc i).isClosed)
  exact ⟨x,mem_iInter.mp hx⟩

def FiniteCompatible (f : K → E) : Prop :=
  ∀ (m : ℕ+) (a b : K), algebraMap K (FiniteAdd K) a - algebraMap K (FiniteAdd K) b ∈ finiteLevel K m →
    algebraMap E (FiniteAdd E) (f a) - algebraMap E (FiniteAdd E) (f b) ∈ finiteLevel E m

def FiniteCongruent (f : K → E) (x : FiniteAdd K) (y : FiniteAdd E) : Prop :=
  ∀ (m : ℕ+) (a : K), x - algebraMap K (FiniteAdd K) a ∈ finiteLevel K m →
    y - algebraMap E (FiniteAdd E) (f a) ∈ finiteLevel E m

theorem FiniteCompatible.limit {f : K → E} (h : FiniteCompatible f) (x : FiniteAdd K) :
    ∃ y : FiniteAdd E, FiniteCongruent f x y := by
  choose a ha using finiteLevel_approx x
  have hp (m : ℕ+) (b : K) (hb : x - algebraMap K (FiniteAdd K) b ∈ finiteLevel K m) :
      algebraMap E (FiniteAdd E) (f b) - algebraMap E (FiniteAdd E) (f (a m)) ∈ finiteLevel E m := by
    apply h
    simpa using (finiteLevel K m).sub_mem (ha m) hb
  obtain ⟨y,hy⟩ := finiteLevel_limit (fun i => algebraMap E (FiniteAdd E) (f (a i)))
    (fun i j => hp i _ (finiteLevel_mul_le i j (ha _)))
  refine ⟨y,?_⟩
  intro i b hb
  simpa using (finiteLevel E i).sub_mem (hy i) (hp i b hb)

end
end Matrices
