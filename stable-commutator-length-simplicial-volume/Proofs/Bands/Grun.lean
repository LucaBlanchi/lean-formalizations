module
public import Proofs.Bands.Outward

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {G H L B : Type} [Group G] [Group H] [Group L] [Group B] {ι : Type}

lemma same_comm (C : Central L B) {x y : L} (h : C.π x = C.π y) (a : L) :
    x*a*x⁻¹ = y*a*y⁻¹ := by
  have hc : y⁻¹*x ∈ C.π.ker := by simp [MonoidHom.mem_ker,h]
  have e := Subgroup.mem_center_iff.mp (C.central hc) a
  calc
    _ = y*((y⁻¹*x)*a)*x⁻¹ := by group
    _ = _ := by rw [← e]; group

lemma agree (C : Central L B) (p q : G →* L) (h : ∀ a, C.π (p a) = C.π (q a))
    {g : G} (hg : g ∈ commutator G) : p g = q g := by
  have e : Set.EqOn p q (commutatorSet G) := by
    rintro _ ⟨x,y,rfl⟩
    rw [map_commutatorElement,map_commutatorElement]
    have ht (a b c : L) (he : C.π a = C.π b) : ⁅a,c⁆ = ⁅b,c⁆ := by
      rw [commutatorElement_def,commutatorElement_def,same_comm C he]
    rw [ht _ _ _ (h x),← inv_inj,commutatorElement_inv,commutatorElement_inv,ht _ _ _ (h y)]
  exact MonoidHom.eqOn_closure e (by rw [commutator_eq_closure] at hg;exact hg)

lemma central_lift (C : Central L B) (p : G →* L) (a : L)
    (h : ∀ x, Commute (C.π a) (C.π (p x))) {g : G} (hg : g ∈ commutator G) :
    Commute (p g) a := by
  have e := agree C ((MulAut.conj a).toMonoidHom.comp p) p (fun x => by
    change C.π (a*p x*a⁻¹) = _
    rw [map_mul,map_mul,map_inv,(h x).eq,mul_inv_cancel_right]) hg
  exact ((mul_inv_eq_iff_eq_mul.mp (show a*p g*a⁻¹ = p g from e))).symm

lemma lift_free (C : Central L B) (f : FreeGroup ι →* B) :
    ∃ g : FreeGroup ι →* L, ∀ x, C.π (g x) = f x := by
  choose t ht using fun i => C.onto (f (FreeGroup.of i))
  have e : C.π.comp (FreeGroup.lift t) = f := by ext i; simp [ht]
  exact ⟨FreeGroup.lift t,DFunLike.congr_fun e⟩

end DiagonalAmalgam.Bands
