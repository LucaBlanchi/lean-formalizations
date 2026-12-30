module

public import Proofs.Quantitative
public import Proofs.PowerMaps
public import Proofs.Sharp

@[expose] public noncomputable section

namespace TwoProfiles.Families
open Module Classical Siblings Tests
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {a b : K} {D P Q T : Type} [Group D] [Group P] [Group Q] [Group T]

namespace Pencil
open SemidirectProduct
variable (A : Pencil p K D)

theorem planeTests {p n c : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {Q : Type} [Group Q] [Finite Q] (hn : 2 ≤ n) (h : Module.finrank (ZMod p) K = n)
    (R : Subgroup Q) (t : R →* Planes.D p) (ht : Function.Surjective t) (hc : Nat.card Q < p^c) :
    Quantitative p n c (if p = 2 then 2*n-1 else 2*n+2) (2*n+2) p R t (planeAction p (E := K)) := by
  let _ := Fintype.ofFinite K
  have hk : Nat.card K = p^n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,h]
  apply (plane p K).assemble R t hn h ht hc (dvd_refl _)
  · intro x
    change p • (show K × K from x) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  · rw [card,hk]
    change p^n*p^n * Nat.card (ZMod p × ZMod p) = _
    rw [Nat.card_prod,Nat.card_zmod,← pow_add,← pow_two,two_mul,← pow_add]
  exact fun _ _ _ i j => plane_left hn h i j

set_option backward.isDefEq.respectTransparency false in
theorem cyclicTests {p n c : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    [Finite K] {Q : Type} [Group Q] [Finite Q] (hn : 2 ≤ n)
    (e : (Fin n → ZMod p) ≃ₗ[ZMod p] K) (R : Subgroup Q) (t : R →* Multiplicative (ZMod p))
    (ht : Function.Surjective t) (hc : Nat.card Q < p^c) :
    Quantitative p n c (2*n+1) (2*n+1) (p^2) R t (cyclicAction e) := by
  cases n with
  | zero => omega
  | succ n =>
    let _ := Fintype.ofFinite K
    have h : finrank (ZMod p) K = n+1 := by rw [← e.finrank_eq,Module.finrank_pi,Fintype.card_fin]
    let C := Frame.regular e
    have hs : Nat.card C.V * p = p^(2*(n+1)+1) := by
      change Nat.card (Fin (n+1) → ZMod (p^2)) * p = _
      rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin,pow_succ p (2*(n+1)),pow_mul]
    have eq : cyclicAction e = (cyclic C).shear := by
      funext a d x
      unfold cyclicAction shear
      apply congrArg (x + ·)
      funext i
      change _ = Layers.embed p (e.symm ((d.toAdd • a)*C.top x) i)
      rw [smul_mul_assoc,← Layers.embed_nat,ZMod.natCast_zmod_val]
      rfl
    rw [eq]
    apply (cyclic C).assemble R t hn h ht hc (dvd_pow_self _ (by decide))
    · intro x
      change (p^2 : ℕ) • (show Fin (n+1) → ZMod (p^2) from x) = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod (p^2)),ZMod.natCast_self,zero_smul]
    · change Nat.card C.V * Nat.card (ZMod p) = _
      rwa [Nat.card_zmod]
    intro T _ _ i j hT
    exact cy_left hn h i j C (by rwa [hs])

end Pencil
end TwoProfiles.Families
