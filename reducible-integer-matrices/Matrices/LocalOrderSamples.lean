module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Finset

variable {a q : ℕ} {A : Type} [AddCommGroup A]

abbrev mults (A : Type) [AddCommGroup A] (q : ℕ) :=
  (nsmulAddMonoidHom (α := A) q).range

abbrev Samples (A : Type) [AddCommGroup A] (a q : ℕ) := (Fin a → A) ⧸ mults (Fin a → A) q

theorem samples_finite (A : Type) [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]
    (a : ℕ) (hq : q ≠ 0) : Finite (Samples A a q) := by
  let : (mults (Fin a → A) q).FiniteIndex :=
    ⟨by rw [mults,AddSubgroup.index_range_nsmul]; exact pow_ne_zero _ hq⟩
  infer_instance

def samplesIn [Fintype (Samples A a q)] (H : Submodule ℤ A) :
    Finset (Samples A a q) := by
  classical
  exact univ.filter (fun y => ∀ i,(Quotient.out y) i ∈ H)

theorem sample_difference (x : Fin a → A) (q : ℕ) :
    ∃ z,Quotient.out (x : Samples A a q) - x = q • z := by
  obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_iff_sub_mem (N := mults (Fin a → A) q)).mp
    (Quotient.out_eq' (x : Samples A a q))
  exact ⟨z,hz.symm⟩

theorem mem_samplesIn [Fintype (Samples A a q)] (H : Submodule ℤ A) (y : Samples A a q) :
    y ∈ samplesIn H ↔ ∀ i,(Quotient.out y) i ∈ H := by
  classical
  simp [samplesIn]

theorem mk_mem_samplesIn [Fintype (Samples A a q)] (H : Submodule ℤ A)
    (hq : H.toAddSubgroup.index ∣ q) (x : Fin a → A) :
    (x : Samples A a q) ∈ samplesIn H ↔ ∀ i,x i ∈ H := by
  rw [mem_samplesIn]
  obtain ⟨z,hz⟩ := sample_difference x q
  have hh (i : Fin a) : (Quotient.out (x : Samples A a q)) i - x i ∈ H := by
    change (Quotient.out (x : Samples A a q) - x) i ∈ H
    rw [hz,Pi.smul_apply]
    obtain ⟨m,hm⟩ := hq
    rw [hm,mul_comm,mul_smul]
    exact H.toAddSubgroup.nsmul_mem (H.toAddSubgroup.nsmul_index_mem _) _
  exact forall_congr' fun i => ⟨fun h => by simpa using H.sub_mem h (hh i),
    fun h => by simpa using H.add_mem (hh i) h⟩

theorem samplesIn_weight [Fintype (Samples A a q)] (H : Submodule ℤ A)
    (hq : H.toAddSubgroup.index ∣ q) :
    Fintype.card (Samples A a q) = H.toAddSubgroup.index^a * (samplesIn (a := a) (q := q) H).card := by
  classical
  let L := AddSubgroup.pi Set.univ (fun _ : Fin a => H.toAddSubgroup)
  let f := QuotientAddGroup.mk' (mults (Fin a → A) q)
  have hk : f.ker ≤ L := by
    rw [QuotientAddGroup.ker_mk']
    rintro _ ⟨x,rfl⟩ i _
    change q • x i ∈ H
    obtain ⟨m,hm⟩ := hq
    rw [hm,mul_comm,mul_smul]
    exact H.toAddSubgroup.nsmul_mem (H.toAddSubgroup.nsmul_index_mem _) _
  have he : (L.map f).index = H.toAddSubgroup.index^a := by
    rw [AddSubgroup.index_map_eq _ (QuotientAddGroup.mk'_surjective _) hk]
    simp [L,AddSubgroup.index_pi]
  have hs : ((L.map f : Set (Samples A a q))).toFinset = samplesIn H := by
    ext y
    rw [Set.mem_toFinset,mem_samplesIn]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (mem_samplesIn _ _).mp ((mk_mem_samplesIn H hq x).mpr fun i => hx i (Set.mem_univ _))
    · intro hy
      exact ⟨Quotient.out y,fun i _ => hy i,Quotient.out_eq' y⟩
  rw [← hs,← he,Set.toFinset_card,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  exact (L.map f).index_mul_card.symm

end
end Matrices.LocalOrder
