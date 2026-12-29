module
public import Proofs.Finite
public import Proofs.Diagonal

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Monoid Function
universe u

variable {B J F : Type u} [Group B] [Group J] [Group F]
variable (p : F →* B) (hp : Surjective p) (j : B →* J)

theorem generate (S : Subgroup (Presented p hp j))
    (h₀ : ∀ a, base p hp j a ∈ S) (h₁ : ∀ a, xs p hp j a ∈ S)
    (h₂ : ∀ a, ys p hp j a ∈ S) : S = ⊤ := by
  let f := (base p hp j).codRestrict S h₀
  let x := (xs p hp j).codRestrict S h₁
  let y := (ys p hp j).codRestrict S h₂
  have ht : Subgroup.closure (Set.univ : Set F) = ⊤ := by simp
  obtain ⟨t,⟨a,b,c⟩,_⟩ := presentation p hp j ht f x y
    (fun s _ r _ => Subtype.ext (xs_comm p hp j s r).eq)
    (fun s _ => Subtype.ext (xs_edge p hp j s))
  have he : S.subtype.comp t = MonoidHom.id _ := by
    refine presentation_unique p hp j _ _ ?_ ?_ ?_
    · rw [MonoidHom.comp_assoc,a]; rfl
    · rw [MonoidHom.comp_assoc,b]; rfl
    · rw [MonoidHom.comp_assoc,c]; rfl
  apply top_unique
  intro z _
  have hz : (S.subtype.comp t) z ∈ S := (t z).property
  rw [he] at hz
  exact hz

/-- Finite normal generation suffices for the first stage of the construction. -/
theorem finite_generation [Group.FG J] (hF : (⊤ : Subgroup F).IsFinitelyNormallyGenerated) :
    Group.FG (Presented p hp j) := by
  obtain ⟨T,ht,hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG J)
  obtain ⟨U,hu,hgen⟩ := hF
  let a := base p hp j
  let x := xs p hp j
  let y := ys p hp j
  let S := Subgroup.closure (a '' T ∪ x '' U)
  have incl (g : J) : a g ∈ S := by
    have le : Subgroup.closure T ≤ S.comap a :=
      (Subgroup.closure_le _).mpr (fun z hz => Subgroup.subset_closure (Or.inl ⟨z,hz,rfl⟩))
    rw [ht] at le
    exact le (Subgroup.mem_top g)
  have norm : (S.comap x).Normal := by
    constructor
    intro z hz g
    change x (g*z*g⁻¹) ∈ S
    have e : x g * y g = a (j (p g)) := xs_edge p hp j g
    have h : x g * y g ∈ S := e.symm ▸ incl _
    have c : y g * x z = x z * y g := (xs_comm p hp j z g).symm.eq
    have mem : x g * y g * x z * (x g * y g)⁻¹ ∈ S :=
      S.mul_mem (S.mul_mem h hz) (S.inv_mem h)
    rw [mul_assoc (x g) (y g),c,← mul_assoc, mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at mem
    rwa [map_mul,map_mul,map_inv]
  have hx (g : F) : x g ∈ S := by
    have le : Subgroup.normalClosure U ≤ S.comap x :=
      Subgroup.normalClosure_le_normal (fun z hz => Subgroup.subset_closure (Or.inr ⟨z,hz,rfl⟩))
    rw [hgen] at le
    exact le (Subgroup.mem_top g)
  have hy (g : F) : y g ∈ S := by
    have e : x g * y g = a (j (p g)) := xs_edge p hp j g
    exact (S.mul_mem_cancel_left (hx g)).mp (e.symm ▸ incl _)
  exact Group.fg_iff.mpr ⟨_,generate p hp j S incl hx hy,(hfin.image _).union (hu.image _)⟩

end DiagonalAmalgam
