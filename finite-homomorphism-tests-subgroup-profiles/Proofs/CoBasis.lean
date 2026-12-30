module

public import Proofs.Reps

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]

namespace Orbit
variable (P : Subgroup Q) (A : Act P) [Finite Q]

def valAt (q : Q) : coinduce P A →* A where
  toFun x := x.val q
  map_mul' _ _ := rfl
  map_one' := rfl

def atom (q : Q) (x : A) := (coinduce P A).ρ q⁻¹ (insert P A x)

lemma atom_mul (q g : Q) (x : A) :
    (coinduce P A).ρ g (atom P A q x) = atom P A (q*g⁻¹) x := by
  rw [atom,atom,← mul_apply,mul_inv_rev,inv_inv]

lemma atom_p (q : Q) (p : P) (x : A) :
    atom P A (p.val*q) x = atom P A q (A.ρ p⁻¹ x) := by
  rw [atom,atom,mul_inv_rev,mul_apply]
  exact congrArg _ ((insert_resp P A) p⁻¹ x).symm

lemma atom_eq (q : Q) (x : A) : valAt P A q (atom P A q x) = x := by
  change support P A x (q*q⁻¹) = x
  rw [mul_inv_cancel]
  exact eval_insert P A x

lemma atom_ne {q t : Q} (h : idx P t ≠ idx P q) (x : A) :
    valAt P A t (atom P A q x) = 1 := by
  change support P A x (t*q⁻¹) = 1
  rw [support,dite_eq_right ((idx_iff P _ _).not.mp h)]

lemma univ_atom [Fintype (Q ⧸ P)] (x : coinduce P A) :
    ∏ i : Q ⧸ P, atom P A (rep P i) (valAt P A (rep P i) x) = x := by
  apply (coEquiv P A).injective
  funext i
  change valAt P A (rep P i) _ = valAt P A (rep P i) _
  rw [map_prod,prod_eq_single i]
  · exact atom_eq _ _ _ _
  · intro j _ hj
    exact atom_ne P A (by rw [idx_rep,idx_rep]; exact Ne.symm hj) _
  · simp

lemma ext_atom {f g : coinduce P A →* G} (h : ∀ q x, f (atom P A q x) = g (atom P A q x)) :
    f = g := by
  let _ := Fintype.ofFinite (Q ⧸ P)
  apply MonoidHom.ext
  intro x
  rw [← univ_atom P A x]
  exact prod_induction _ (fun z => f z = g z)
    (fun x y hx hy => by rw [map_mul,map_mul,hx,hy]) (by simp) (fun i _ => h _ _)

section
variable {B : Type} [CommGroup B] [Fintype (Q ⧸ P)] (u : Q → (A →* B))

def integrate : coinduce P A →* B :=
  ∏ i : Q ⧸ P, (u (rep P i)).comp (valAt P A (rep P i))

lemma integrate_rep (i : Q ⧸ P) (x : A) :
    integrate P A u (atom P A (rep P i) x) = u (rep P i) x := by
  rw [integrate,MonoidHom.finsetProd_apply,prod_eq_single i]
  · rw [MonoidHom.comp_apply,atom_eq]
  · intro j _ hj
    rw [MonoidHom.comp_apply,atom_ne _ _ (by rw [idx_rep,idx_rep]; exact hj),map_one]
  · simp

lemma integrate_atom (hu : ∀ q (p : P) x, u (p.val*q) x = u q (A.ρ p⁻¹ x))
    (q : Q) (x : A) : integrate P A u (atom P A q x) = u q x := by
  obtain ⟨i,p,h⟩ : ∃ (i : Q ⧸ P) (p : P), q = p.val*rep P i := ⟨_,_,(rebuild P q).symm⟩
  rw [h,atom_p,integrate_rep,hu]

end
end Orbit

end TwoProfiles.Tests.Act
