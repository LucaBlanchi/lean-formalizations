module

public import Proofs.Dividing

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

def Column (p : G →* D) (n : ℕ) (F : Mix D G M) :=
  Equi p F ∧ F [] = 0 ∧ ∀ x, VCycle p n (F x)

lemma Column.vzero (h : Column p n F) : v F = 0 := funext fun l => (h.2.2 l).2.2

lemma Column.sub (h : Column p n F) (k : Column p n H) : Column p n (F-H) :=
  ⟨h.1.sub k.1,by simp [h.2.1,k.2.1],fun x => (h.2.2 x).sub (k.2.2 x)⟩

lemma Column.smul (h : Column p n F) (m : ℕ) : Column p n (m • F) :=
  ⟨h.1.smul m,by simp [h.2.1],fun x => (h.2.2 x).smul m⟩

lemma Column.move (h : Column p n F) (w : D → D) (hw : ∀ a b, w (a*b) = a * w b) :
    Column p n (res w F) := ⟨h.1.move w hw,h.2.1,fun _ => h.2.2 _⟩

lemma Column.hor (h : Column p n F) : Column p n (d F) := by
  refine ⟨h.1.hor,rfl,fun x => ⟨?_,h.1.hor.ker x,congrFun (by rw [vd,h.vzero,map_zero] :
    v (d F) = 0) x⟩⟩
  suffices ∀ L : Mix D G M, (∀ x, Pure (n+1) (L x)) → Pure (n+1) (d L x) from
    this F (fun y => (h.2.2 y).1)
  induction x with
  | nil => exact fun _ _ => Pure.zero
  | cons a x ih =>
    intro L hL; rw [d_cons]; exact (hL _).sub (ih _ (fun y => hL (a::y)))

lemma Column.step (h : Column p n F) (w : D → D) (hw : ∀ a b, w (a*b) = a * w b) :
    Column p n (K id w F) := by
  refine ⟨h.1.step w hw,rfl,fun x => ⟨?_,(h.1.step w hw).ker x,congrFun (by
    rw [vk,h.vzero,map_zero] : v (K id w F) = 0) x⟩⟩
  suffices ∀ L : Mix D G M, (∀ x, Pure (n+1) (L x)) → Pure (n+1) (K id w L x) from
    this F (fun y => (h.2.2 y).1)
  induction x with
  | nil => exact fun _ _ => Pure.zero
  | cons a x ih =>
    intro L hL; rw [k_cons]; exact (hL _).sub (ih _ (fun y => hL (a::y)))

lemma Column.divide (hp : Function.Surjective p) {m : ℕ} (h : Inverts p.ker M n m)
    (hf : Column p n F) :
    ∃ Z B, Column p n Z ∧ Equi p B ∧ B [] = 0 ∧ v B = F - m • Z := by
  choose s hs using fun x => hp x
  choose X hx b hb he using fun x => (hf.2.2 x).divide hp h
  refine ⟨spread s X,spread s b,⟨spread_equi hs (fun x => (hx x).2.1),rfl,?_⟩,
    spread_equi hs hb,rfl,?_⟩
  · intro l
    refine ⟨?_,(spread_equi hs (fun x => (hx x).2.1)).ker _,?_⟩
    · cases l with
      | nil => exact Pure.zero
      | cons a l => exact (hx _).1.res _
    cases l with
    | nil => exact map_zero d
    | cons a l => rw [spread,← res_d,(hx _).2.2,map_zero]
  funext l; rw [v_app,Pi.sub_apply,Pi.smul_apply]
  cases l with
  | nil => rw [spread,spread,map_zero,hf.2.1,smul_zero,sub_zero]
  | cons a l =>
    rw [spread,spread,← res_d,he,map_sub,map_nsmul]
    exact congrArg (· - _) (spread_on hs hf.1 a l)

end ProfiniteFibres.Ordinary
