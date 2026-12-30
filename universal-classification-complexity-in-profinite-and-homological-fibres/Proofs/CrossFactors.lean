module

public import Proofs.RetractBase

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P B : Type} [Group P] [Group B] {p : P →* B} {t : P →* Torus}
  {φ : B →* MulAut RankFour}

open SemidirectProduct FreeBase

variable {α : P →* MulAut A}

lemma torus_kernel [Infinite B] (hi : Independent B) (hJ : Independent t.ker)
    (hp : Function.Surjective p) {U : Subgroup P} [U.FiniteIndex] {x y : P}
    (hc : Across U x y) (hx : t x = 1) (hy : p y ≠ 1) : x = 1 := by
  have : (U.map p).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective U hp
  have hex : ∃ a ∈ U, MulAut.conj a y * y⁻¹ ≠ 1 := by
    by_contra! h
    apply hy
    apply trivial_centralizer hi (U.map p)
    rintro _ ⟨a,ha,rfl⟩
    have hh := h a ha
    rw [mul_inv_eq_one,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hh
    exact (show Commute a y from hh).map p
  obtain ⟨a,ha,he⟩ := hex
  have hk : MulAut.conj a y * y⁻¹ ∈ t.ker := by
    simp [MonoidHom.mem_ker,MulAut.conj_apply,mul_comm,mul_assoc]
  let u : t.ker := ⟨x,hx⟩
  let v : t.ker := ⟨_,hk⟩
  have h : Across (U.comap t.ker.subtype) u v :=
    Across.pull _ t.ker.subtype_injective (hc.symm.orbit _ ha).symm
  exact congrArg Subtype.val ((h.elim hJ).resolve_right (fun e => he (congrArg Subtype.val e)))

lemma cross_lattice [IsMulTorsionFree A] {U : Subgroup (Ext α)} [U.FiniteIndex]
    {x y : Ext α} (hc : Across U x y) (hn : ∀ a, α x.right a = a → a = 1) :
    α y.right = 1 := by
  apply MulEquiv.ext
  intro a
  let b := a ^ scale U
  have hb : (inl b : Ext α) ∈ U := (up U a).property
  have he := (hc.symm.orbit _ hb).comm.symm
  have he' : MulAut.conj (inl b) y * y⁻¹ = inl (b * (α y.right b)⁻¹) := by
    rw [map_mul,map_inv,← conjugate_inl,MulAut.conj_apply]; group
  rw [he'] at he
  have h : α x.right (b * (α y.right b)⁻¹) = b * (α y.right b)⁻¹ := by
    apply inl_injective (φ:=α)
    rw [← conjugate_inl,he.eq,mul_inv_cancel_right]
  have e := (mul_inv_eq_one.mp (hn _ h)).symm
  unfold b at e
  rw [map_pow] at e
  exact pow_left_injective (scale_ne U) e

lemma center {U : Subgroup (Ext α)} [U.FiniteIndex]
    {v : P} (hv : ∀ a, α v a = a ^ 2)
    [IsMulTorsionFree A] {x : Ext α} (hx : x.right = 1)
    (hc : ∀ y ∈ U, Commute y x) : x = 1 := by
  let n := scale U
  let z : Ext α := inr v ^ n
  have hz : z ∈ U := U.normalCore_le (U.normalCore.pow_index_mem _)
  rw [fibre_identity hx] at hc ⊢
  have he : α (v ^ n) x.left = x.left := by
    apply inl_injective (φ:=α)
    rw [show v ^ n = z.right by change v ^ n = rightHom z; unfold z; rw [map_pow,rightHom_inr],← conjugate_inl,(hc _ hz).eq,mul_inv_cancel_right]
  rw [map_pow,pow_apply hv] at he
  have hn : 1 < 2 ^ n := one_lt_pow₀ (by decide) (scale_ne U)
  have he' : x.left ^ (2 ^ n - 1) = 1 := by
    apply mul_right_cancel (b:=x.left)
    rw [← pow_succ,Nat.sub_add_cancel hn.le,he,one_mul]
  have hh : x.left = 1 := pow_left_injective (Nat.sub_pos_of_lt hn).ne' (he'.trans (one_pow _).symm)
  rw [hh,map_one]

end ProfiniteFibres.Dilation
