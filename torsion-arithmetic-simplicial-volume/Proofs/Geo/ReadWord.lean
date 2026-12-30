module

public import Proofs.Geo.Length

/-! Reading independent families from the last differing degree. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {S : Finset ℕ} {N : ℕ → ℕ} {c : Chains R X m}

def allWords (c : Chains R X m) (f : ∀ i : S, Fin (N i) → cocycles R X i)
    (x : ∀ i : S, Fin (N i)) : c.support → R :=
  ∑ i : S, word c i (f i (x i))

lemma words_injective (v : ∀ i : S, i.val ≤ m) (w : ∀ i j : S, i.val%2 = j.val%2)
    (hc : RelativeCycle A c) (f : ∀ i : S, Fin (N i) → cocycles R X i)
    (e : ∀ i : S, Function.Injective (fun x => cap A c i (f i x))) :
    Function.Injective (allWords c f) := by
  intro x y g
  by_contra b
  let T := univ.filter (fun i => x i ≠ y i)
  have t : T.Nonempty := by
    obtain ⟨i,u⟩ := Function.ne_iff.mp b
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  let j := T.max' t
  have q : x j ≠ y j := (mem_filter.mp (max'_mem T t)).2
  have d := congrArg (readBack A c (m-j.val)) g
  rw [allWords,allWords,map_sum,map_sum,←sub_eq_zero,←sum_sub_distrib] at d
  rw [sum_eq_single j] at d
  · exact q (e j (sub_eq_zero.mp d))
  · intro i _ h
    by_cases z : x i = y i
    · rw [z,sub_self]
    have a : i ≤ j := le_max' T _ (mem_filter.mpr ⟨mem_univ _,z⟩)
    have l : i.val < j.val := lt_of_le_of_ne a (fun u => h (Subtype.ext u))
    rw [lower_zero A c hc _ _ l (v j) (w i j),lower_zero A c hc _ _ l (v j) (w i j),sub_zero]
  exact fun z => False.elim (z (mem_univ _))

lemma cap_scale (A : X.Subcomplex) (c : Chains R X m) (r : R) (a : cocycles R X d) :
    cap A (r • c) d a = cap A c d (r • a) := by
  let F : X _⦋m⦌ → ModBoundaries R A (m-d) :=
    fun x => a.val (front d x) • classOf R A (back (m-d) x)
  have q := map_smul (Finsupp.linearCombination R F) r c
  rw [lc_eval,lc_eval,smul_sum] at q
  simp only [cap,LinearMap.comp_apply,readBack,word,LinearMap.coe_mk,AddHom.coe_mk,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  simp only [F,←mul_smul] at q
  simpa only [mul_left_comm,mul_comm,mul_assoc] using q

end Profile

end CapVolume
