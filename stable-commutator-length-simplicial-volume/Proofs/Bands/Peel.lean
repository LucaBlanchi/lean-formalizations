module
public import Proofs.Bands.Corners

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}

structure Step (φ : ∀ i, B →* A i) (w t : Route I A) (a : Arrow I B) (F : Sheets I A) : Prop where
  seam : a.seam = false
  disks : ∀ j, Disks (F j)
  count : (F false).length + (F true).length = 1
  supply : ∀ j, arc φ j a :: stock j w ~ (F j).flatten ++ stock j t
  exits : ∀ j, tips j w ~ joint a j :: tips j t

lemma Step.wrap {w t : Route I A} {a : Arrow I B} {F : Sheets I A} (h : Step φ w t a F)
    (l r : Route I A) : Step φ (l++w++r) (l++t++r) a F := by
  refine ⟨h.seam,h.disks,h.count,fun j => ?_,fun j => ?_⟩
  · simp only [stock_append,append_assoc]
    have p := (h.supply j).append_right (stock j r)
    rw [cons_append,append_assoc] at p
    exact perm_middle.symm.trans ((p.append_left _).trans (perm_append_comm_assoc _ _ _))
  simp only [tips_append,append_assoc]
  have p := (h.exits j).append_right (tips j r)
  rw [cons_append] at p
  exact (p.append_left _).trans perm_middle

lemma peel_local {u v : I} (w t : Word I (A i)) (m : Word I (A (!i)))
    (hw : Walk u w x) (ht : Walk y t v) (hm : Walk x m y)
    (pw : 1 ≤ degree w) (pt : 1 ≤ degree t) (pm : 1 ≤ degree m) (z : B)
    (e : φ (!i) z = wt m) (hn : 2 ≤ degree m) :
    Step φ [⟨i,u,x,w,hw,pw⟩,⟨!i,x,y,m,hm,pm⟩,⟨i,y,v,t,ht,pt⟩]
      [patch φ i hw ht pw pt z] (link i x y z) (leaf (!i) (m ++ [⟨y,x,(φ (!i) z)⁻¹,false⟩])) := by
  refine ⟨by cases i <;>rfl,leaf_valid _ _ (disk_of_turn hm hn z e),leaf_count _ _,?_,?_⟩
  · intro j
    rcases show j=i ∨ j=(!i) from by cases i <;> cases j <;> simp with rfl|rfl
    · simp [leaf,patch,takeSide]
      exact perm_middle.symm
    simp [leaf,patch,takeSide]
    exact (perm_append_comm (l₁ := [_]) (l₂ := m))
  intro j
  rcases show j=i ∨ j=(!i) from by cases i <;> cases j <;> simp with rfl|rfl <;> simp [patch]

lemma peel_three {u v : I} {w : Route I A} (a b c : Run I A)
    (h : Across i u (a::b::c::w) j v)
    (e : wt b.arrows ∈ (φ b.side).range) (hb : ready φ b) :
    ∃ (m : Run I A) (s : Arrow I B) (F : Sheets I A),
      Across i u (m::w) j v ∧ ready φ m ∧
      value φ [a,b,c] = value φ [m] ∧ Step φ [a,b,c] [m] s F := by
  have hn := hb e
  obtain ⟨z,hz⟩ := e
  rcases a with ⟨ia,xa,ya,a,ha,pa⟩
  rcases b with ⟨ib,xb,yb,b,hb',pb⟩
  rcases c with ⟨ic,xc,yc,c,hc,pc⟩
  simp only [across_cons] at h
  obtain ⟨rfl,rfl,rfl,rfl,he,rfl,hw⟩ := h
  rw [Bool.not_not] at he
  subst ic
  refine ⟨_,_,_,?_,patch_ready ha hc pa pc z,?_,peel_local a c b ha hc hb' pa pc pb z hz hn⟩
  · exact ⟨rfl,rfl,hw⟩
  simp only [value_cons,value_nil,mul_one,patch_same]
  unfold place
  rw [hz]

end DiagonalAmalgam.Bands
