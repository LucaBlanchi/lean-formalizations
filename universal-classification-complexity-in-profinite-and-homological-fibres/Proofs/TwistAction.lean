module

public import Proofs.Diagonal

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
abbrev Act (G M : Type) [Group G] [AddCommGroup M] := G →* AddMonoid.End M
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

def op (ρ : Act G M) (a : G) : M →+ M := ρ a

def Triv (p : G →* D) (ρ : Act G M) := ∀ a : p.ker, ρ a = 1

def Diagonal (p : G →* D) (ρ : Act G M) (F : Mix D G M) :=
  ∀ a, diag p a F = post (post (op ρ a)) F

omit [Group D] in
lemma post_comp {X : Type} [AddCommGroup X] (g : N →+ X) (f : M →+ N) (y : Raw D M) :
    post g (post f y) = post (g.comp f) y := rfl
omit [Group G] [Group D] in
lemma post_comp' {X : Type} [AddCommGroup X] (g : N →+ X) (f : M →+ N) (y : Mix D G M) :
    post (post g) (post (post f) y) = post (post (g.comp f)) y := rfl

lemma Diagonal.val (h : Diagonal p ρ F) (a : G) (l : List D) :
    res (a * ·) (F (l.map (p a * ·))) = post (op ρ a) (F l) := congrFun (h a) l
lemma Diagonal.zero : Diagonal p ρ 0 := by intro a; rw [map_zero,map_zero]
lemma Diagonal.add (h : Diagonal p ρ F) (k : Diagonal p ρ H) : Diagonal p ρ (F+H) := by
  intro a; rw [map_add,h a,k a,map_add]
lemma Diagonal.sub (h : Diagonal p ρ F) (k : Diagonal p ρ H) : Diagonal p ρ (F-H) := by
  intro a; rw [map_sub,h a,k a,map_sub]
lemma Diagonal.neg (h : Diagonal p ρ F) : Diagonal p ρ (-F) := by
  intro a; rw [map_neg,h a,map_neg]
lemma Diagonal.smul (h : Diagonal p ρ F) (m : ℕ) : Diagonal p ρ (m • F) := by
  intro a; rw [map_nsmul,h a,map_nsmul]
lemma Diagonal.hor (h : Diagonal p ρ F) : Diagonal p ρ (d F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (d F)) = _
  rw [res_d,post_d,post_d]
  exact congrArg d (h _)
lemma Diagonal.ver (h : Diagonal p ρ F) : Diagonal p ρ (v F) := by
  intro a; funext l
  rw [diag_app,v_app,res_d,h.val,post_app,v_app,post_d]
lemma Diagonal.sign (h : Diagonal p ρ F) : Diagonal p ρ (sgn F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (sgn F)) = _
  rw [← sgn_res,sgn_post,sgn_post]; exact congrArg sgn (h _)
lemma Diagonal.tot (h : Diagonal p ρ F) : Diagonal p ρ (T F) := h.hor.add h.ver.sign
lemma Diagonal.step (h : Diagonal p ρ F) (w : D → D) (hw : ∀ a b, w (a*b) = a * w b) :
    Diagonal p ρ (K id w F) := by
  intro a
  change post (res (a * ·)) (res (p a * ·) (K id w F)) = _
  rw [res_k,post_k,post_k]
  have e := congrArg (K id w) (h a)
  change K id w (post (res (a * ·)) (res (p a * ·) F)) = _ at e
  rw [post_res,k_res] at e
  rw [show w ∘ (p a * ·) = (p a * ·) ∘ w from funext (hw _)]
  exact e
lemma Diagonal.ker (h : Diagonal p ρ F) (t : Triv p ρ) (l : List D) (a : p.ker) :
    res (a.val * ·) (F l) = F l := by
  have e := h.val a l
  rw [show (p a * ·) = id from funext (fun x => by rw [show p a = 1 from a.property,one_mul]; rfl),List.map_id,op,t a] at e
  exact e

def Inter (ρ : Act G M) (σ : Act G N) (f : M →+ N) :=
  ∀ a, f.comp (op ρ a) = (op σ a).comp f
def applyTo (b : M →+ N) : Mix D G M →+ Mix D G N := post (post b)

lemma Diagonal.act (h : Diagonal p ρ F) {b : M →+ N} (hb : Inter ρ σ b) :
    Diagonal p σ (applyTo b F) := by
  intro a; funext l
  rw [diag_app,applyTo,post_app,← post_res,h.val,post_app,post_app,post_comp,post_comp,hb]

omit [Group G] [Group D] in
lemma act_v (b : M →+ N) (F : Mix D G M) : applyTo b (v F) = v (applyTo b F) :=
  funext fun _ => post_d _ _

end ProfiniteFibres.Ordinary.Twisted
