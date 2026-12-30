module

public import Proofs.TwistChoice
public import Proofs.Vertical

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}
def Row (p : G →* D) (ρ : Act G M) (n : ℕ) (F : Mix D G M) :=
  Diagonal p ρ F ∧ F [] = 0 ∧ ∀ x, VCycle p n (F x)

lemma Row.vzero (h : Row p ρ n F) : v F = 0 := funext fun l => (h.2.2 l).2.2

lemma Row.sub (h : Row p ρ n F) (k : Row p ρ n H) : Row p ρ n (F-H) :=
  ⟨h.1.sub k.1,by simp [h.2.1,k.2.1],fun x => (h.2.2 x).sub (k.2.2 x)⟩

lemma Row.smul (h : Row p ρ n F) (m : ℕ) : Row p ρ n (m • F) :=
  ⟨h.1.smul m,by simp [h.2.1],fun x => (h.2.2 x).smul m⟩

lemma Row.hor (t : Triv p ρ) (h : Row p ρ n F) : Row p ρ n (d F) := by
  refine ⟨h.1.hor,rfl,fun x => ⟨?_,h.1.hor.ker t x,congrFun (by rw [vd,h.vzero,map_zero] :
    v (d F) = 0) x⟩⟩
  suffices ∀ L : Mix D G M, (∀ x, Pure (n+1) (L x)) → Pure (n+1) (d L x) from
    this F (fun y => (h.2.2 y).1)
  induction x with
  | nil => exact fun _ _ => Pure.zero
  | cons a x ih =>
    intro L hL; rw [d_cons]; exact (hL _).sub (ih _ (fun y => hL (a::y)))

lemma Row.step (t : Triv p ρ) (h : Row p ρ n F) (w : D → D) (hw : ∀ a b, w (a*b) = a * w b) :
    Row p ρ n (K id w F) := by
  refine ⟨h.1.step w hw,rfl,fun x => ⟨?_,(h.1.step w hw).ker t x,congrFun (by
    rw [vk,h.vzero,map_zero] : v (K id w F) = 0) x⟩⟩
  suffices ∀ L : Mix D G M, (∀ x, Pure (n+1) (L x)) → Pure (n+1) (K id w L x) from
    this F (fun y => (h.2.2 y).1)
  induction x with
  | nil => exact fun _ _ => Pure.zero
  | cons a x ih =>
    intro L hL; rw [k_cons]; exact (hL _).sub (ih _ (fun y => hL (a::y)))

lemma Row.act (h : Row p ρ n F) {b : M →+ N} (hb : Inter ρ σ b) (t : Triv p σ) :
    Row p σ n (applyTo b F) := by
  refine ⟨h.1.act hb,?_,fun l => ⟨?_,(h.1.act hb).ker t l,?_⟩⟩
  · rw [applyTo,post_app,h.2.1,map_zero]
  · intro y hy; rw [applyTo,post_app,post_app,(h.2.2 _).1 y hy,map_zero]
  rw [applyTo,post_app,← post_d,(h.2.2 _).2.2,map_zero]

end ProfiniteFibres.Ordinary.Twisted
