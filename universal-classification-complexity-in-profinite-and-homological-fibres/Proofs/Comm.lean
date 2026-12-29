module

public import Proofs.Affine

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

open Subgroup
open scoped Pointwise

lemma in_comm {G : Type} [Group G] {H : Subgroup G} {x : G} (h : x ∈ H) :
    x ∈ Commensurable.commensurator H := by
  rw [Commensurable.commensurator_mem_iff,conj_smul_eq_self_of_mem h]

lemma comm_power {G : Type} [Group G] {H : Subgroup G} {T g : G}
    (h : T ∈ Commensurable.commensurator H) (hg : g ∈ H) :
    ∃ k : ℕ, k ≠ 0 ∧ MulAut.conj T (g^k) ∈ H := by
  rw [Commensurable.commensurator_mem_iff] at h
  let L := MulAut.conj T • H
  let D := H.subgroupOf L
  have : D.FiniteIndex := ⟨h.2.relIndex_ne_zero⟩
  let z : L := ⟨MulAut.conj T g,(mem_smul_pointwise_iff_exists _ _ _).mpr ⟨g,hg,rfl⟩⟩
  refine ⟨D.normalCore.index,FiniteIndex.index_ne_zero,?_⟩
  rw [map_pow]
  exact mem_subgroupOf.mp (D.normalCore_le (D.normalCore.pow_index_mem z))

abbrev J := proj.range
abbrev P : Aut →* J := proj.rangeRestrict
def image (n : ℕ) : W n →* J := P.comp (rho n)
def Gamma (n : ℕ) := (image n).range
def Comm (n : ℕ) := Commensurable.commensurator (Gamma n)

lemma image_faithful (n : ℕ) : Function.Injective (image n) :=
  fun _ _ h => faithful n (congrArg Subtype.val h)

variable {n : ℕ}

lemma push_comm {T : J} (h : T ∈ Comm n) {p : Point} (hp : Cusp n p) :
    Cusp n (T.val p) := by
  obtain ⟨w,hw,he⟩ := cusp_fixed hp
  obtain ⟨k,hk,hg⟩ := comm_power h (show image n w ∈ Gamma n from ⟨w,rfl⟩)
  obtain ⟨u,hu⟩ := hg
  rw [← map_pow] at hu
  apply fixed_cusp
  refine ⟨u,?_,?_⟩
  · intro hn
    rw [hn,map_one] at hu
    have := (MulAut.conj T).injective (hu.symm.trans (map_one _).symm)
    have hh := image_faithful n (this.trans (map_one _).symm)
    exact hw (pow_left_injective hk (hh.trans (one_pow k).symm))
  · have hh : perm n u = T.val * perm n (w^k) * T.val⁻¹ := congrArg Subtype.val hu
    have hf : perm n (w^k) p = p := by
      clear hu hk hh
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ,map_mul,Equiv.Perm.mul_apply,he,ih]
    rw [map_pow] at hf; simp [hh,hf]

lemma comm_inf {T : J} (hn : 2 ≤ n) (h : T ∈ Comm n) (he : T.val none = none) :
    T ∈ Gamma n := by
  obtain ⟨S,hs⟩ := T.property
  obtain ⟨a,b,ha,hf⟩ := act_affine (T:=S) (hs ▸ he)
  rw [hs] at hf
  have hp : Preserves n a b := by
    intro x
    unfold Holds
    rw [← hf]
    refine ⟨push_comm h,fun hh => ?_⟩
    have := push_comm ((Comm n).inv_mem h) hh
    simpa using this
  obtain ⟨rfl,k,rfl⟩ := only_translations hn ha hp
  refine ⟨tr n ^ k,Subtype.ext ?_⟩
  change perm n _ = T.val
  apply Equiv.ext; intro x
  cases x with
  | none =>
    rw [he,map_zpow]
    clear hp hf
    have hn' := tr_fix (n:=n)
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add,zpow_one,Equiv.Perm.mul_apply,hn',ih]
    | pred k ih =>
      have hi : (perm n (tr n))⁻¹ none = none := by
        apply (perm n (tr n)).injective
        simp [hn']
      rw [zpow_sub,zpow_one,Equiv.Perm.mul_apply,hi,ih]
  | some x => rw [tr_shift,hf,one_mul]

theorem comm_eq (hn : 2 ≤ n) : Comm n = Gamma n := by
  apply le_antisymm _ (fun _ hx => in_comm hx)
  intro T ht
  obtain ⟨w,hw⟩ := push_comm ht (show Cusp n none from ⟨1,by simp⟩)
  have he : image n w ∈ Gamma n := ⟨w,rfl⟩
  have hg := comm_inf hn ((Comm n).mul_mem ((Comm n).inv_mem (in_comm he)) ht) (by
    change (perm n w)⁻¹ (T.val none) = none
    rw [← hw]; simp)
  simpa using (Gamma n).mul_mem he hg

end ProfiniteFibres.Line
