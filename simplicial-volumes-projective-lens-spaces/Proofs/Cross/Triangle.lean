module

public import Proofs.Cross.ProbeStep

/-! Triangular generators for a submodule of an arbitrary free abelian group. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Triangular
variable {M : Type} [AddCommGroup M] [LinearOrder ι] (f : M →ₗ[ℤ] (ι →₀ ℤ))

def Below (i : ι) (x : M) := ∀ j, i < j → f x j = 0

def lead (i : ι) : Ideal ℤ where
  carrier := {t | ∃ x, Below f i x ∧ f x i = t}
  zero_mem' := ⟨0,fun _ _ => by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨x,h,rfl⟩ ⟨y,g,rfl⟩
    exact ⟨x+y,fun j e => by simp [h j e,g j e],by simp⟩
  smul_mem' := by
    rintro a b ⟨x,h,rfl⟩
    exact ⟨a • x,fun j e => by simp [h j e],by simp⟩

lemma pivots : ∃ v : ι → M, ∀ i, Below f i (v i) ∧ (f (v i) i = 0 → v i = 0) ∧
    ∀ x, Below f i x → f (v i) i ∣ f x i := by
  apply Classical.axiomOfChoice (r:=fun i y => Below f i y ∧ (f y i = 0 → y = 0) ∧
    ∀ x, Below f i x → f y i ∣ f x i)
  intro i
  have q := Submodule.IsPrincipal.generator_mem (lead f i)
  by_cases e : Submodule.IsPrincipal.generator (lead f i) = 0
  · refine ⟨0,fun j _ => by simp,fun _ => rfl,fun x h => ?_⟩
    rw [map_zero,Finsupp.zero_apply,←e]
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp ⟨x,h,rfl⟩
  obtain ⟨x,h,t⟩ := q
  refine ⟨x,h,fun u => (e (t.symm.trans u)).elim,fun y g => ?_⟩
  rw [t]
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp ⟨y,g,rfl⟩

variable {f} {v : ι → M}

lemma unique_sum (h : ∀ i, Below f i (v i)) (e : ∀ i, f (v i) i = 0 → v i = 0)
    (s : Finset ι) (u : ι → ℤ) (q : f (∑ i ∈ s, u i • v i) = 0) :
    ∑ i ∈ s, u i • v i = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|g
    · simp
    obtain ⟨j,l,w⟩ := exists_max_image s id g
    have d : u j • v j = 0 := by
      have t := congrArg (fun z : ι →₀ ℤ => z j) q
      simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
        smul_eq_mul,Finsupp.zero_apply] at t
      rw [sum_eq_single_of_mem j l] at t
      · rcases mul_eq_zero.mp t with p|p
        · rw [p,zero_smul]
        rw [e j p,smul_zero]
      intro i d n
      rw [h i j (lt_of_le_of_ne (w i d) n),mul_zero]
    rw [←add_sum_erase _ _ l,d,zero_add] at q ⊢
    exact ih _ (erase_ssubset l) q

end Triangular

end CyclicBar.Geo
