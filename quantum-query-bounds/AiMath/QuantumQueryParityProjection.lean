module

public import AiMath.QuantumQueryWalshSubsetProjection

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix

noncomputable def complementFrequencies {n : ℕ} (A : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  A.image (fun S => Sᶜ)

 theorem complementFrequencies_mem {n : ℕ} (A : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    S ∈ complementFrequencies A ↔ Sᶜ ∈ A := by
  constructor
  · rintro h
    obtain ⟨T,hT,hTS⟩ := Finset.mem_image.mp h
    have he : T=Sᶜ := by rw [← hTS]; simp
    rwa [← he]
  · intro h
    exact Finset.mem_image.mpr ⟨Sᶜ,h,by simp⟩

 theorem complementFrequencies_cutoff_cover (n q : ℕ) (hq : n/2≤q) :
    cutoff n q ∪ complementFrequencies (cutoff n q)=Finset.univ := by
  ext S
  simp only [Finset.mem_union,complementFrequencies_mem,Finset.mem_univ,iff_true]
  exact complementary_cutoff_coverage n q hq S

/-- Complementing the Fourier-index set leaves its kernel on even inputs
unchanged, a literal consequence of complementary-character agreement. -/
theorem complementFrequencies_even_kernel {n : ℕ} (A : Finset (Finset (Fin n))) (x y : EvenCube n) :
    walshSubsetProjection (complementFrequencies A) x.1 y.1=walshSubsetProjection A x.1 y.1 := by
  simp only [walshSubsetProjection_kernel,complementFrequencies]
  rw [Finset.sum_image]
  · simp only [complementary_walsh_agree_even]
  · intro S hS T hT h
    have hh := congrArg (fun U : Finset (Fin n) => Uᶜ) h
    simpa using hh

noncomputable def doubleFrequencies (n q : ℕ) : Finset (Finset (Fin n)) :=
  cutoff n q ∩ complementFrequencies (cutoff n q)

 theorem doubleFrequencies_complement_invariant (n q : ℕ) :
    complementFrequencies (doubleFrequencies n q)=doubleFrequencies n q := by
  ext S
  simp [complementFrequencies_mem,doubleFrequencies,and_comm]

/-- Inclusion-exclusion for the actual cutoff sets gives the printed parity
restriction identity entrywise. Projection of the double frequencies is
restricted to even inputs; its idempotence is proved separately. -/
theorem parity_projection_identity (n q : ℕ) (hq : n/2≤q) (x y : EvenCube n) :
    2*cutoffMatrix n q x.1 y.1 = (1 : Matrix (EvenCube n) (EvenCube n) ℝ) x y+
      walshSubsetProjection (doubleFrequencies n q) x.1 y.1 := by
  have hh := congrArg (fun M : Matrix (Cube n) (Cube n) ℝ => M x.1 y.1)
    (walshSubsetProjection_union_inter (cutoff n q) (complementFrequencies (cutoff n q)))
  rw [complementFrequencies_cutoff_cover n q hq,walshSubsetProjection_full] at hh
  simp only [Matrix.add_apply,walshSubsetProjection_cutoff] at hh
  rw [complementFrequencies_even_kernel,walshSubsetProjection_cutoff] at hh
  have hid : (1 : Matrix (Cube n) (Cube n) ℝ) x.1 y.1 =
      (1 : Matrix (EvenCube n) (EvenCube n) ℝ) x y := by
    by_cases h : x=y
    · subst y; simp
    · have hxy : x.1≠y.1 := fun he => h (Subtype.ext he)
      simp [Matrix.one_apply,h,hxy]
  rw [hid] at hh
  dsimp only [doubleFrequencies]
  linarith

#print axioms parity_projection_identity
end AiMath.Quantum
