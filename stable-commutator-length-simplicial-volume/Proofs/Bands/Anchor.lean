module
public import Proofs.Bands.Attach
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

variable {G H : Type} [Group G] [Group H]

def shear (u : G → ℤ) : G →* Equiv.Perm (G × ℤ) where
  toFun g :=
    { toFun := fun (x,n) => (g*x,n+u (g*x)-u x)
      invFun := fun (x,n) => (g⁻¹*x,n+u (g⁻¹*x)-u x)
      left_inv := by rintro ⟨x,n⟩; simp
      right_inv := by rintro ⟨x,n⟩; simp }
  map_one' := by ext ⟨x,n⟩ <;> simp
  map_mul' := by
    intro x y
    apply Equiv.ext
    rintro ⟨z,n⟩
    change (x*y*z,n+u (x*y*z)-u z) = (x*(y*z),n+u (y*z)-u z+u (x*(y*z))-u (y*z))
    rw [mul_assoc];congr 1;ring

lemma endless [Nontrivial G] : ∃ t : Coprod G G, Injective (zpowersHom _ t) := by
  classical
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  let t : Coprod G G := Coprod.inl g * Coprod.inr g⁻¹
  let u (x : G) : ℤ := if x = 1 then 1 else 0
  let f := Coprod.lift (shear u) (shear (fun _ : G => 0))
  have step (n : ℤ) : f t (1,n) = (1,n+1) := by
    simp [f,t,Equiv.Perm.mul_apply,shear,u,hg]
  have e (n : ℤ) : (f t ^ n) (1,0) = (1,n) := by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => rw [add_comm, zpow_add,zpow_one,Equiv.Perm.mul_apply,ih,step,add_comm]
    | pred i ih =>
      apply (f t).injective
      rw [← Equiv.Perm.mul_apply,show f t * f t ^ (-(i:ℤ)-1) = f t ^ ((1:ℤ)+(-(i:ℤ)-1)) by rw [zpow_add,zpow_one],show (1:ℤ)+(-(i:ℤ)-1) = -i by ring,step]
      simpa using ih
  refine ⟨t,?_⟩
  intro a b h
  change t^a.toAdd = t^b.toAdd at h
  have he := congrArg f h
  rw [map_zpow,map_zpow] at he
  exact Multiplicative.toAdd.injective (by simpa [e] using congrArg (fun p : Equiv.Perm (G × ℤ) => p (1,0)) he)

lemma anchor : ∃ (A : Type) (_ : Group A), Group.IsPerfect A ∧ Group.IsFinitelyPresented A ∧
    ∃ t : A, Injective (zpowersHom _ t) := by
  let A := alternatingGroup (Fin 5)
  have : Group.IsPerfect A := Group.isPerfect_def.mpr (commutator_alternatingGroup_eq_top (by simp))
  refine ⟨Coprod A A,inferInstance,perfect_of_abelian ?_,inferInstance,endless⟩
  intro K _ p
  apply Coprod.hom_ext
  · exact MonoidHom.ext (fun x => from_perfect (p.comp Coprod.inl) x)
  · exact MonoidHom.ext (fun x => from_perfect (p.comp Coprod.inr) x)

end DiagonalAmalgam.Bands
