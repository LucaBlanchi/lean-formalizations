module

public import Proofs.CoordinatesMod

@[expose] public noncomputable section

namespace NonNormalTower.Mapping

open Classical

variable {p A : ℕ} [hp : Fact p.Prime] {Y : Type} [Finite Y] {α : Motion (Bg A) Y}

def collect (h : HasPOrders p α) (hc : Nat.Coprime p A) (ha : 0 < A) :
    Blocks p α →+ Cellular α :=
  letI := Fintype.ofFinite (Orbits α)
  { toFun := fun w => ∑ u, decode h hc ha u (w u)
    map_zero' := by simp
    map_add' := by simp [Finset.sum_add_distrib] }

variable (h : HasPOrders p α) (hc : Nat.Coprime p A) (ha : 0 < A)
include h hc ha

lemma collect_basis (u : Orbits α) : collect h hc ha (basis p α u) = gen α u.out := by
  let := Fintype.ofFinite (Orbits α)
  simp only [collect, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_eq_single u]
  · simp [basis,decode_one]
  · intro j _ hj
    simp [basis,Pi.single_eq_of_ne hj]
  · simp

lemma collect_left : Function.LeftInverse (collect h hc ha) (vector_solve h ha).extend := by
  have he : (collect h hc ha).comp (vector_solve h ha).extend = AddMonoidHom.id _ := by
    apply Mapping.ext
    intro y
    rw [AddMonoidHom.comp_apply, Solves.extend_gen,vector,map_nsmul,collect_basis,
      AddMonoidHom.id_apply]
    exact ((gen_solves α).normalized h hc y).symm
  exact fun z => DFunLike.congr_fun he z

lemma onto_blocks : Function.Surjective (vector_solve h ha).extend := by
  let := Fintype.ofFinite (Orbits α)
  intro w
  refine ⟨collect h hc ha w,?_⟩
  have he (u : Orbits α) :
      (vector_solve h ha).extend (decode h hc ha u (w u)) =
        Pi.single (M := fun u => ZMod (modulus p α u)) u (w u) := by
    obtain ⟨j,hj⟩ := ZMod.intCast_surjective (w u)
    rw [← hj,decode_int,map_zsmul,Solves.extend_gen,vector,base_zero h,pow_zero,one_smul,
      cls_out,basis,← Pi.single_smul,zsmul_eq_mul,mul_one]
  simp only [collect, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum]
  simp only [he]
  funext u
  rw [Finset.sum_apply,Fintype.sum_pi_single]

def diagonal (h : HasPOrders p α) (hc : Nat.Coprime p A) (ha : 0 < A) :
    Cellular α ≃+ Blocks p α :=
  AddEquiv.ofBijective (vector_solve h ha).extend
    ⟨(collect_left h hc ha).injective,onto_blocks h hc ha⟩

end NonNormalTower.Mapping
