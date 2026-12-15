module

public import Matrices.LocalOrderOver
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open Module

variable {A : Type} [AddCommGroup A]

/-- Pull back the subgroup of the quotient killed by m. -/
def cut (N H : Submodule ℤ A) (m : ℕ) : Submodule ℤ A :=
  H ⊓ N.comap ((nsmulAddMonoidHom (α := A) m).toIntLinearMap)

theorem mem_cut {N H : Submodule ℤ A} {m : ℕ} {x : A} :
    x ∈ cut N H m ↔ x ∈ H ∧ m • x ∈ N := Iff.rfl

theorem le_cut {N H : Submodule ℤ A} (h : N ≤ H) (m : ℕ) : N ≤ cut N H m :=
  fun _ hx => ⟨h hx,N.toAddSubgroup.nsmul_mem hx _⟩

theorem cut_stable {N H : Submodule ℤ A} {v : A →ₗ[ℤ] A}
    (hn : ∀ x ∈ N,v x ∈ N) (hh : ∀ x ∈ H,v x ∈ H) (m : ℕ) :
    ∀ x ∈ cut N H m,v x ∈ cut N H m := by
  intro x hx
  obtain ⟨h,k⟩ := mem_cut.mp hx
  exact mem_cut.mpr ⟨hh x h,by rw [← map_nsmul]; exact hn _ k⟩

theorem cut_reflect {N H J : Submodule ℤ A} {m z : ℕ}
    (hn : N.toAddSubgroup.index = m*z) (hc : Nat.Coprime J.toAddSubgroup.index z)
    (he : cut N H m ≤ cut N J m) : H ≤ J := by
  intro x hx
  have hh : z • x ∈ cut N H m := mem_cut.mpr ⟨H.toAddSubgroup.nsmul_mem hx _,by
    rw [← mul_smul,← hn]; exact N.toAddSubgroup.nsmul_index_mem x⟩
  have hj := (mem_cut.mp (he hh)).1
  obtain ⟨a,b,hab⟩ := hc.isCoprime
  have hx' := J.add_mem (J.smul_mem a (show (J.toAddSubgroup.index : ℤ) • x ∈ J by
      rw [natCast_zsmul]; exact J.toAddSubgroup.nsmul_index_mem x))
    (J.smul_mem b (show (z:ℤ) • x ∈ J by rw [natCast_zsmul]; exact hj))
  rwa [smul_smul,smul_smul,← add_smul,hab,one_smul] at hx'

variable [Module.Free ℤ A] [Module.Finite ℤ A]

private theorem index_divides {H K : Submodule ℤ A} {n : ℕ}
    (h : ∀ x ∈ K,n • x ∈ H) :
    H.toAddSubgroup.relIndex K.toAddSubgroup ∣ n^finrank ℤ K := by
  have he : K.toAddSubgroup.map (nsmulAddMonoidHom (α := A) n) ≤ H.toAddSubgroup := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hm := AddSubgroup.relIndex_dvd_of_le_left K.toAddSubgroup he
  rw [AddSubgroup.relIndex_map_nsmul] at hm
  exact hm

theorem cut_relIndex {N H : Submodule ℤ A} {m z t : ℕ}
    (h : N ≤ H) (hc : Nat.Coprime m z) (ht : t ∣ m)
    (he : N.toAddSubgroup.relIndex H.toAddSubgroup = t*z) :
    N.toAddSubgroup.relIndex (cut N H m).toAddSubgroup = t := by
  let K := cut N H m
  have h₁ := index_divides (H := N) (K := K) (n := m) (fun _ hx => (mem_cut.mp hx).2)
  have h₂ := index_divides (H := K) (K := H) (n := z) (fun x hx =>
    mem_cut.mpr ⟨H.toAddSubgroup.nsmul_mem hx _,by
      obtain ⟨q,hq⟩ := ht
      have hh := (N.toAddSubgroup.addSubgroupOf H.toAddSubgroup).nsmul_index_mem (⟨x,hx⟩ : H)
      change N.toAddSubgroup.relIndex H.toAddSubgroup • x ∈ N at hh
      rw [he,mul_smul] at hh
      rw [hq,mul_comm,mul_smul]
      exact N.toAddSubgroup.nsmul_mem hh _⟩)
  have hf := (AddSubgroup.relIndex_mul_relIndex N.toAddSubgroup K.toAddSubgroup
    H.toAddSubgroup (le_cut h m) (fun _ hx => (mem_cut.mp hx).1)).trans he
  apply Nat.dvd_antisymm
  · exact ((hc.pow_left _).of_dvd_left h₁).dvd_of_dvd_mul_right
      (dvd_of_mul_right_eq _ hf)
  · exact (((hc.of_dvd_left ht).pow_right _).of_dvd_right h₂).dvd_of_dvd_mul_right
      (dvd_of_mul_right_eq _ hf.symm)

end
end Matrices.LocalOrder
