module

public import Proofs.Pieces
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical

variable {Q : Type} [Group Q] (P : Subgroup Q) (A : Act P)

def coSpace : Subgroup (Q → A) where
  carrier := {u | ∀ (p : P) (q : Q), u (p.val*q) = A.ρ p (u q)}
  one_mem' := fun p _ => (map_one (A.ρ p)).symm
  mul_mem' {u v} hu hv := by
    intro p q
    simp only [Pi.mul_apply,hu p q,hv p q,map_mul]
  inv_mem' {u} hu := by
    intro p q
    simp only [Pi.inv_apply,hu p q,map_inv]

def support (a : A) (q : Q) : A := if h : q ∈ P then A.ρ ⟨q,h⟩ a else 1

lemma mem_coSpace (a : A) : support P A a ∈ coSpace P A := by
  intro p q
  by_cases h : q ∈ P
  · have hh := P.mul_mem p.2 h
    unfold support
    rw [dite_eq_left hh,dite_eq_left h]
    exact A.mul_apply p ⟨q,h⟩ a
  · have hh : p.val*q ∉ P := fun e => h (by simpa using P.mul_mem (P.inv_mem p.2) e)
    unfold support
    rw [dite_eq_right hh,dite_eq_right h,map_one]

variable [Finite Q]

def coinduce : Act Q :=
  create (coSpace P A)
    (fun q u => ⟨fun x => u.val (x*q),fun p g => by
      dsimp only
      rw [mul_assoc]
      exact u.2 p _⟩)
    (fun _ => Subtype.ext (funext fun _ => by simp))
    (fun _ _ _ => Subtype.ext (funext fun _ => by simp [mul_assoc]))
    (fun _ _ _ => rfl)

def insert : A →* coinduce P A where
  toFun x := ⟨support P A x,mem_coSpace P A x⟩
  map_one' := by
    apply Subtype.ext
    funext q
    change support P A 1 q = 1
    unfold support
    split <;> simp
  map_mul' x y := by
    apply Subtype.ext
    funext q
    change support P A (x*y) q = support P A x q * support P A y q
    unfold support
    split <;> simp

def evaluate : coinduce P A →* A where
  toFun u := u.val 1
  map_one' := rfl
  map_mul' _ _ := rfl

lemma insert_resp : A.Respects ((coinduce P A).restrict P.subtype) (insert P A) := by
  intro p x
  apply Subtype.ext
  funext q
  change support P A (A.ρ p x) q = support P A x (q*p.val)
  by_cases h : q ∈ P
  · have hh := P.mul_mem h p.2
    unfold support
    rw [dite_eq_left hh,dite_eq_left h]
    exact (A.mul_apply ⟨q,h⟩ p x).symm
  · have hh : q*p.val ∉ P := fun e => h (by simpa using P.mul_mem e (P.inv_mem p.2))
    unfold support
    rw [dite_eq_right hh,dite_eq_right h]

lemma evaluate_resp : ((coinduce P A).restrict P.subtype).Respects A (evaluate P A) := by
  intro p u
  change u.val (1*p.val) = A.ρ p (u.val 1)
  rw [one_mul]
  simpa only [mul_one] using u.2 p 1

lemma eval_insert (x : A) : evaluate P A (insert P A x) = x := by
  change support P A x 1 = x
  unfold support
  rw [dite_eq_left P.one_mem]
  exact A.one_apply _

theorem Bounded.subgroup {m : ℕ} (h : Bounded Q m) : Bounded P m := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b,fun A hk hi => ?_⟩
  have hc : (coinduce P A).Killed m := fun u => Subtype.ext (funext fun q => hk (u.val q))
  obtain ⟨d⟩ := pieces _ hc
  let V (i) := (d.U i).restrict P.subtype
  let e : (coinduce P A).restrict P.subtype ≃* pi V := d.e
  have he : ((coinduce P A).restrict P.subtype).Respects (pi V) e :=
    fun p x => d.resp p.val x
  obtain ⟨i,hi,_⟩ := hi.retract V (e.toMonoidHom.comp (insert P A))
    ((evaluate P A).comp e.symm.toMonoidHom)
    (he.comp (insert_resp P A)) ((evaluate_resp P A).comp he.symm)
    (fun x => by
      change evaluate P A (e.symm (e (insert P A x))) = x
      erw [e.symm_apply_apply,eval_insert])
  exact hi.trans (hb _ (d.killed i) (d.ind i))

end TwoProfiles.Tests.Act
