module

public import Proofs.Identify

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {C : Frame p K} {a b : K}


lemma line_scalar (L R : K →+ K) (hi : Function.Injective R)
    (hs : Function.Surjective R) (h : ∀ x, ∃ c : ZMod p, L x = c • R x) :
    ∃ c : ZMod p, ∀ x, L x = c • R x := by
  obtain ⟨t,ht⟩ := hs 1
  obtain ⟨c,hc⟩ := h t
  refine ⟨c,fun x => ?_⟩
  obtain ⟨d,hd⟩ := h x
  obtain ⟨u,hu⟩ := h (x+t)
  by_cases he : d = u
  · rw [map_add,map_add,hc,hd,he,smul_add,ht] at hu
    have e : c = u := (smul_left_injective (ZMod p) one_ne_zero) (add_left_cancel hu)
    rw [hd,e,he]
  · have eq : (d-u) • R x = (u-c) • R t := by
      rw [sub_smul,sub_smul,← hd,← hc]
      rw [map_add,map_add,smul_add] at hu
      exact sub_eq_sub_iff_add_eq_add.mpr (hu.trans (add_comm _ _))
    let r := (d-u)⁻¹*(u-c)
    have hx : x = r • t := by
      apply hi
      rw [ZMod.map_smul,mul_smul,← eq,inv_smul_smul₀ (sub_ne_zero.mpr he)]
    rw [hx,ZMod.map_smul,ZMod.map_smul,hc,smul_comm r]

namespace G

lemma iso_of_intertwines (S : K ≃ₗ[ZMod p] K) (c : ZMod p) (hc : c ≠ 0)
    (he : ∀ x, S (a*x) = c • (b*S x)) (C : Frame p K) :
    Nonempty (G C a ≃* G C b) := by
  obtain ⟨t,ht,hs⟩ := C.lift_equiv S
  let e : G C a ≃ G C b := (coords C a).trans
    ((Equiv.prodCongr t.toEquiv (Equiv.mulLeft₀ c hc)).trans (coords C b).symm)
  refine ⟨{ e with map_mul' := ?_ }⟩
  intro x y
  change (⟨t (x*y).v,c*(x*y).t⟩ : G C b) = ⟨t x.v,c*x.t⟩ * ⟨t y.v,c*y.t⟩
  apply G.ext
  · simp only [v_mul,map_add,hs,map_smul,ht,he,mul_smul]
    rw [smul_comm x.t c]
  · exact mul_add c x.t y.t

lemma iso_of_lines (ha : a ≠ 0) (hb : b ≠ 0) (S : K ≃+ K)
    (h : ∀ x, ∃ c : ZMod p, S (a*x) = c • (b*S x)) (C : Frame p K) :
    Nonempty (G C a ≃* G C b) := by
  let L : K →+ K := S.toAddMonoidHom.comp (AddMonoidHom.mulLeft a)
  let R : K →+ K := (AddMonoidHom.mulLeft b).comp S.toAddMonoidHom
  have hi : Function.Injective R := fun _ _ he => S.injective (mul_left_cancel₀ hb he)
  have hs : Function.Surjective R := fun y => ⟨S.symm (y/b),by
    change b*S (S.symm (y/b)) = y
    rw [S.apply_symm_apply,mul_div_cancel₀ _ hb]⟩
  obtain ⟨c,hc⟩ := line_scalar L R hi hs h
  have hn : c ≠ 0 := by
    intro hz
    have he : S (a*1) = c • R 1 := hc 1
    rw [mul_one,hz,zero_smul,← S.map_zero] at he
    exact ha (S.injective he)
  let T : K ≃ₗ[ZMod p] K := { S with map_smul' := ZMod.map_smul S }
  exact iso_of_intertwines T c hn hc C

end G
end TwoProfiles.Siblings
