module

public import Proofs.Geo.Fundamental
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! Integral cycle projection via triangular generators.
Adapted from the sibling lens-space project, Cross.Triangle and Cross.RetractCycles. -/

@[expose] public noncomputable section
namespace CapVolume
open Finset
open scoped Classical

variable {ι : Type*}

namespace Triangular
variable {M : Type*} [AddCommGroup M] [LinearOrder ι] (f : M →ₗ[ℤ] (ι →₀ ℤ))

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

namespace Triangular
variable {M : Type*} [AddCommGroup M] {f : M →ₗ[ℤ] (ι →₀ ℤ)} {v : ι → M}

lemma eliminate [LinearOrder ι] [ord : WellFoundedLT ι] (h : ∀ i, Below f i (v i))
    (g : ∀ i x, Below f i x → f (v i) i ∣ f x i) (x : M) :
    ∃ w : ι →₀ ℤ, f x = f (Finsupp.linearCombination ℤ v w) := by
  let L := Finsupp.linearCombination ℤ v
  have t (i : ι) : ∀ z, Below f i z → ∃ w, f z = f (L w) := by
    induction i using ord.induction with
    | ind i ih =>
      intro z e
      obtain ⟨a,q⟩ := g i z e
      let y := z - a • v i
      have j (k : ι) (u : k ∈ (f y).support) : k < i := by
        by_contra! p
        apply Finsupp.mem_support_iff.mp u
        rcases p.eq_or_lt with rfl|b
        · simp [y,q,mul_comm]
        simp [y,e k b,h i k b]
      obtain ⟨w,m⟩ : ∃ w, f y = f (L w) := by
        rcases (f y).support.eq_empty_or_nonempty with u|u
        · exact ⟨0,by simp [Finsupp.support_eq_empty.mp u]⟩
        obtain ⟨k,s,b⟩ := exists_max_image _ id u
        exact ih k (j k s) y fun j l =>
          Finsupp.notMem_support_iff.mp fun r => l.not_ge (b j r)
      refine ⟨w+Finsupp.single i a,?_⟩
      rw [map_add,map_add,←m]
      simp [L,y]
  rcases (f x).support.eq_empty_or_nonempty with u|u
  · exact ⟨0,by simp [Finsupp.support_eq_empty.mp u]⟩
  obtain ⟨i,_,b⟩ := exists_max_image _ id u
  exact t i x fun j e => Finsupp.notMem_support_iff.mp fun r => e.not_ge (b j r)

lemma split (f : M →ₗ[ℤ] (ι →₀ ℤ)) :
    ∃ p : M →ₗ[ℤ] M, (∀ x, f (p x) = 0) ∧ ∀ x, f x = 0 → p x = x := by
  obtain ⟨_,_⟩ := exists_wellFoundedLT ι
  obtain ⟨v,u⟩ := pivots f
  let L := Finsupp.linearCombination ℤ v
  have e (x) := eliminate (fun i => (u i).1) (fun i => (u i).2.2) x
  choose w t using e
  have t : ∀ x, f x = f (L (w x)) := t
  have j (x y : ι →₀ ℤ) (e : f (L x) = f (L y)) : L x = L y := by
    have d : f (L (x-y)) = 0 := by rw [map_sub,map_sub,e,sub_self]
    have b : L (x-y) = 0 := unique_sum (fun i => (u i).1) (fun i => (u i).2.1)
      (x-y).support (x-y) d
    rwa [map_sub,sub_eq_zero] at b
  let k : M →ₗ[ℤ] M := {
    toFun := fun x => L (w x)
    map_add' := fun x y => by
      rw [←map_add]
      exact j _ _ (by rw [←t,map_add,map_add,map_add,←t,←t])
    map_smul' := fun a x => by
      change L (w (a • x)) = a • L (w x)
      rw [←map_smul]
      exact j _ _ (by rw [←t,map_smul,map_smul,map_smul,←t]) }
  refine ⟨LinearMap.id-k,fun x => ?_,fun x h => ?_⟩
  · change f (x-L (w x)) = 0
    rw [map_sub];exact sub_eq_zero.mpr (t x)
  change x-L (w x) = x
  rw [j (w x) 0 (by rw [←t,h,map_zero,map_zero]),map_zero,sub_zero]

end Triangular

end CapVolume
