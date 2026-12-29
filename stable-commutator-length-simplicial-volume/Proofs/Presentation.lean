module
public import Proofs.Vertex
public import Proofs.Amalgam

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Function
universe u
variable {F B J K : Type u} [Group F] [Group B] [Group J] [Group K]
variable (p : F →* B) (hp : Surjective p) (j : B →* J)

abbrev Presented := Amalgam j (cover p hp).edge

def base : J →* Presented p hp j := first _ _
def xs : F →* Presented p hp j := (second j (cover p hp).edge).comp (X p hp)
def ys : F →* Presented p hp j := (second j (cover p hp).edge).comp (Y p hp)

theorem xs_comm (a b : F) : Commute (xs p hp j a) (ys p hp j b) := by
  unfold Commute SemiconjBy xs ys
  simp only [MonoidHom.comp_apply,← map_mul]
  rw [(xy_comm p hp a b).eq]

theorem xs_edge (a : F) : xs p hp j a * ys p hp j a = base p hp j (j (p a)) := by
  simp only [xs,ys,base,MonoidHom.comp_apply,← map_mul,xy_edge,amalgam_edge]

theorem presentation_unique (f g : Presented p hp j →* K)
    (e : f.comp (base p hp j) = g.comp (base p hp j))
    (a : f.comp (xs p hp j) = g.comp (xs p hp j))
    (b : f.comp (ys p hp j) = g.comp (ys p hp j)) : f = g := by
  apply Monoid.PushoutI.hom_ext_nonempty
  rintro (_|_)
  · exact e
  · change f.comp (second j (cover p hp).edge) = g.comp (second j (cover p hp).edge)
    apply MonoidHom.ext
    intro z
    obtain ⟨s,t,rfl⟩ := xy_generate p hp z
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun a s) (DFunLike.congr_fun b t)

/-- The displayed commutators and diagonal relations on generators suffice. -/
theorem presentation {S : Set F} (gen : Subgroup.closure S = ⊤)
    (f : J →* K) (x y : F →* K)
    (comm : ∀ a ∈ S, ∀ b ∈ S, Commute (x a) (y b))
    (diag : ∀ a ∈ S, x a * y a = f (j (p a))) :
    ∃! t : Presented p hp j →* K, t.comp (base p hp j) = f ∧
      t.comp (xs p hp j) = x ∧ t.comp (ys p hp j) = y := by
  have hc := commute_all gen x y comm
  have hm : combine x y hc = (f.comp j).comp p := MonoidHom.eq_of_eqOn_dense gen diag
  have h (a : F) : x a * y a = f (j (p a)) := DFunLike.congr_fun hm a
  obtain ⟨v,hx,hy⟩ := lift_pair p hp x y hc (by
    intro a ha
    rw [h,show p a = 1 from ha,map_one,map_one])
  have he : f.comp j = v.comp (cover p hp).edge := by
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := hp z
    simp only [MonoidHom.comp_apply,← xy_edge,map_mul,← h]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hx a).symm (DFunLike.congr_fun hy a).symm
  obtain ⟨t,ht,ht'⟩ := universal _ _ _ _ he
  have hu : t.comp (xs p hp j) = x := by rw [xs,← MonoidHom.comp_assoc,ht',hx]
  have hw : t.comp (ys p hp j) = y := by rw [ys,← MonoidHom.comp_assoc,ht',hy]
  refine ⟨t,⟨ht,hu,hw⟩,?_⟩
  rintro g ⟨e,a,b⟩
  exact presentation_unique p hp j _ _ (e.trans ht.symm) (a.trans hu.symm) (b.trans hw.symm)

end DiagonalAmalgam
