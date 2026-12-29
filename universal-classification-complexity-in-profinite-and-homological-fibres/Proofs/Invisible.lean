module

public import Proofs.FiniteCycle

@[expose] public noncomputable section

namespace ProfiniteFibres.Higman

open Monoid Doubling

lemma fp_wide {A C : Type} [Group A] [Group C] [Group.IsFinitelyPresented A]
    [Group.FG C] (f : Bool → C →* A) :
    Group.IsFinitelyPresented (PushoutI (G:=Family A) f) := by
  let L : A →* PushoutI (G:=Family A) f := PushoutI.of (G:=Family A) (φ:=f) false
  let R : A →* PushoutI (G:=Family A) f := PushoutI.of (G:=Family A) (φ:=f) true
  let p := Glue.left (f false) (f true)
  let q := Glue.right (f false) (f true)
  let u := Glue.lift (f false) (f true) L R (by
    apply MonoidHom.ext
    intro x; exact (PushoutI.of_apply_eq_base (G:=Family A) f false x).trans
      (PushoutI.of_apply_eq_base (G:=Family A) f true x).symm)
  let v := PushoutI.lift (G:=Family A) (φ:=f) (fun i => if i then q else p) (p.comp (f false))
    (by intro i; cases i; rfl; exact MonoidHom.ext fun x => (Glue.identify _ _ x).symm)
  have he : u.comp v = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty
    intro i; apply MonoidHom.ext; intro a
    cases i <;> simp only [u,v,MonoidHom.comp_apply,PushoutI.lift_of]
    · change u (p a) = _
      simp [u,p,Glue.lift,Glue.left]; rfl
    · change u (q a) = _
      simp [u,q,Glue.lift,Glue.right]; rfl
  have he' : v.comp u = MonoidHom.id _ := by
    apply Glue.ext
    · apply MonoidHom.ext; intro a
      change v (u (p a)) = p a
      have hh : u (p a) = L a := by simp [u,p,Glue.lift,Glue.left]; rfl
      rw [hh]; simp [v,L]
    · apply MonoidHom.ext; intro a
      change v (u (q a)) = q a
      have hh : u (q a) = R a := by simp [u,q,Glue.lift,Glue.right]; rfl
      rw [hh]; simp [v,R]
  exact Group.IsFinitelyPresented.equiv (MonoidHom.toMulEquiv u v he' he)

instance fp_W : Group.IsFinitelyPresented W := fp_wide middle

lemma trivial_wing {F : Type} [Group F] (f : W →* F) (ha : f (port false a) = 1)
    (hb : f (port false b) = 1) (hc : f (port true b) = 1) : f = 1 := by
  apply PushoutI.hom_ext_nonempty
  intro i
  apply PresentedGroup.ext
  intro t
  cases i <;> cases t
  · exact ha
  · exact hb
  · rw [link] at hb; exact hb
  · exact hc

theorem invisible : Invisible H := by
  intro F _ _ f
  obtain ⟨hx,hy,hz,hu⟩ := collapse f
  have h : f = 1 := by
    apply Glue.ext
    · rw [bottom] at hz
      exact trivial_wing _ hx hy hz
    · rw [top] at hx
      exact trivial_wing _ hz hu hx
  intro q; rw [h]; rfl

end ProfiniteFibres.Higman
