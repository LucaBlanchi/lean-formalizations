module

public import Proofs.Double
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

def diag (p : G →* D) (a : G) : Mix D G M →+ Mix D G M :=
  (post (res (a * ·))).comp (res (p a * ·))
lemma diag_app (p : G →* D) (a : G) (F : Mix D G M) (l : List D) :
    diag p a F l = res (a * ·) (F (l.map (p a * ·))) := rfl
def Equi (p : G →* D) (F : Mix D G M) := ∀ a, diag p a F = F

lemma Equi.atList (h : Equi p F) (a : G) (l : List D) :
    res (a * ·) (F (l.map (p a * ·))) = F l := congrFun (h a) l
lemma Equi.zero : Equi p (0:Mix D G M) := fun _ => map_zero _
lemma Equi.add (h : Equi p F) (k : Equi p H) : Equi p (F+H) := by
  intro a; rw [map_add,h a,k a]
lemma Equi.sub (h : Equi p F) (k : Equi p H) : Equi p (F-H) := by
  intro a; rw [map_sub,h a,k a]
lemma Equi.neg (h : Equi p F) : Equi p (-F) := by
  intro a; rw [map_neg,h a]
lemma Equi.smul (h : Equi p F) (m : ℕ) : Equi p (m • F) := by
  intro a; rw [map_nsmul,h a]
lemma Equi.hor (h : Equi p F) : Equi p (d F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (d F)) = _
  rw [res_d,post_d]
  exact congrArg d (h _)
lemma Equi.ver (h : Equi p F) : Equi p (v F) := by
  intro a; funext l
  rw [diag_app,v_app,res_d,h.atList,v_app]
lemma Equi.sign (h : Equi p F) : Equi p (sgn F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (sgn F)) = _
  rw [← sgn_res,sgn_post]; exact congrArg sgn (h _)
lemma Equi.tot (h : Equi p F) : Equi p (T F) := h.hor.add h.ver.sign
lemma Equi.step (h : Equi p F) (w : D → D) (hw : ∀ a b, w (a*b) = a * w b) :
    Equi p (K id w F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (K id w F)) = _
  rw [res_k,post_k]
  have e := congrArg (K id w) (h a)
  change K id w (post (res (a * ·)) (res (p a * ·) F)) = _ at e
  rw [post_res,k_res] at e
  rw [show w ∘ (p a * ·) = (p a * ·) ∘ w from funext (hw _)]
  exact e
lemma Equi.move (h : Equi p F) (w : D → D) (hw : ∀ a b, w (a*b) = a * w b) :
    Equi p (res w F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (res w F)) = _
  rw [res_res,show w ∘ (p a * ·) = (p a * ·) ∘ w from funext (hw _),← res_res,post_res]
  exact congrArg (res w) (h _)
lemma Equi.ker (h : Equi p F) (l : List D) (a : p.ker) :
    res (a.val * ·) (F l) = F l := by
  simpa [show p a = 1 from a.property] using h.atList a l

end ProfiniteFibres.Ordinary
