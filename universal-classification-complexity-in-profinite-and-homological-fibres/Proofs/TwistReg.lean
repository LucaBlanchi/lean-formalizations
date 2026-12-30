module

public import Proofs.TwistAction

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical

def Reg {G D M : Type} [Group G] [Group D] [AddCommGroup M]
    (p : G →* D) (ρ : Act G M) (n : ℕ) (f : Raw D M) :=
  Pure n f ∧ (∀ a l, pre (p a * ·) f l = ρ a (f l)) ∧ f [] = 0

def Cyc {G D M : Type} [Group G] [Group D] [AddCommGroup M]
    (p : G →* D) (ρ : Act G M) (n : ℕ) (f : Raw D M) :=
  Reg p ρ (n+1) f ∧ dx f = 0

def Bound {G D M : Type} [Group G] [Group D] [AddCommGroup M]
    (p : G →* D) (ρ : Act G M) (n : ℕ) (f : Raw D M) :=
  ∃ g, Reg p ρ n g ∧ dx g = f
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable {f g : Raw D M}

lemma Reg.val (h : Reg p ρ n f) (a : G) : res (p a * ·) f = post (op ρ a) f :=
  funext (h.2.1 a)

lemma Reg.zero : Reg p ρ n 0 :=
  ⟨Pure.zero,fun a _ => (map_zero (op ρ a)).symm,rfl⟩
lemma Reg.vanish (h : Reg p ρ 0 f) : f = 0 := by
  funext l; cases l with
  | nil => exact h.2.2
  | cons a l => exact h.1 _ (by simp)

lemma Reg.sub (h : Reg p ρ n f) (k : Reg p ρ n g) : Reg p ρ n (f-g) := by
  refine ⟨h.1.sub k.1,?_,by simp [h.2.2,k.2.2]⟩
  intro a l; exact congrFun (show res (p a * ·) (f-g) = post (op ρ a) (f-g) from by
    rw [map_sub,map_sub,h.val,k.val]) l

lemma Reg.neg (h : Reg p ρ n f) : Reg p ρ n (-f) := by simpa using Reg.zero.sub h
lemma Reg.add (h : Reg p ρ n f) (k : Reg p ρ n g) : Reg p ρ n (f+g) := by
  simpa using h.sub k.neg
lemma Reg.der (h : Reg p ρ n f) : Reg p ρ (n+1) (d f) := by
  refine ⟨h.1.d,?_,rfl⟩
  intro a l; exact congrFun (show res (p a * ·) (d f) = post (op ρ a) (d f) from by
    rw [res_d,h.val,post_d]) l
lemma Reg.der' (h : Reg p ρ (n-1) f) : Reg p ρ n (d f) := by
  cases n with
  | zero => rw [h.vanish,map_zero]; exact Reg.zero
  | succ n => exact h.der
lemma Reg.restr (h : Reg p ρ n f) (u : E →* D) (he : ∀ a, u (q a) = p a) :
    Reg q ρ n (res u f) := by
  refine ⟨h.1.res _,?_,h.2.2⟩
  intro a l; exact congrFun (show res (q a * ·) (res u f) = post (op ρ a) (res u f) by
    rw [res_res,show u ∘ (q a * ·) = (p a * ·) ∘ u from funext (fun x => by
      simp [he]),← res_res,h.val,post_res]) l

lemma Reg.map (h : Reg p ρ n f) {i : M →+ N} (hi : Inter ρ σ i) : Reg p σ n (post i f) := by
  refine ⟨fun l hl => by rw [post_app,h.1 l hl,map_zero],?_,by rw [post_app,h.2.2,map_zero]⟩
  intro a l; exact congrFun (show res (p a * ·) (post i f) = post (op σ a) (post i f) by
    rw [← post_res,h.val,post_comp,post_comp,hi]) l

lemma Reg.cyc (h : Reg p ρ (n+1) f) (e : d f = 0) : Cyc p ρ n f := ⟨h,e⟩
lemma Cyc.eq (h : Cyc p ρ n f) : d f = 0 := h.2
lemma Cyc.zero : Cyc p ρ n 0 := ⟨Reg.zero,dx_zero⟩

end ProfiniteFibres.Ordinary.Twisted
