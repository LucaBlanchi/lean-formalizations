module

public import Proofs.Reach
public import Proofs.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Running one branch backwards identifies an interference experiment
with a transition amplitude in twice the query budget. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {W X A : Type} [Fintype W] {n t q : ℕ} {u v : Cube A → Vec W} {enc : X → Cube A}

theorem Gate.adjoint (G : Gate W) : ∃ H : Gate W,∀ a b,dot (G.act a) b = dot a (H.act b) := by
  have hi : Function.Injective G.act := by
    intro a b he
    by_contra h
    have hu := G.preserve (a-b) (a-b)
    rw [map_sub,he,sub_self] at hu
    exact dot_ne (sub_ne_zero.mpr h) (by rw [← hu];simp [dot])
  let e := LinearEquiv.ofBijective G.act ⟨hi,LinearMap.surjective_of_injective hi⟩
  have h (b) : G.act (e.symm b) = b := e.apply_symm_apply b
  refine ⟨⟨e.symm.toLinearMap,?_⟩,?_⟩
  · intro a b
    change dot (e.symm a) (e.symm b) = _
    rw [← G.preserve,h,h]
  intro a b
  change _ = dot a (e.symm b)
  rw [← G.preserve a (e.symm b),h]

theorem Pure.idle (h : Pure A W t u) : Pure A W (t+1) u := by
  simpa [phase] using h.query (fun _ => none)

theorem Pure.pad (h : Pure A W t u) (ht : t ≤ q) : Pure A W q u := by
  induction ht with
  | refl => exact h
  | step _ ih => exact ih.idle

def shift (p : W → Option A) (v : Cube A → Vec W) (x : Cube A) : Vec W :=
  fun i => phase x (p i)*v x i

theorem dot_shift (p : W → Option A) (u v : Cube A → Vec W) (x : Cube A) :
    dot (shift p u x) (v x) = dot (u x) (shift p v x) := by
  refine sum_congr rfl fun _ _ => ?_
  unfold shift;ring

theorem Pure.split (hu : Pure A W t u) (hv : Pure A W q v) (hn : n ≤ t) :
    ∃ a b,Pure A W n a ∧ Pure A W (t-n+q) b ∧ ∀ x,dot (u x) (v x) = dot (a x) (b x) := by
  induction hu generalizing q v with
  | start a ha =>
    have : n=0 := by omega
    subst n
    exact ⟨_,v,.start _ ha,by simpa using hv,fun _ => rfl⟩
  | @free t u _ G ih =>
    obtain ⟨H,h⟩ := G.adjoint
    obtain ⟨a,b,ha,hb,he⟩ := ih (hv.free H) hn
    exact ⟨_,_,ha,hb,fun x => (h _ _).trans (he x)⟩
  | @query t u hu p ih =>
    by_cases h : n = t+1
    · subst n
      refine ⟨_,_,hu.query p,?_,fun _ => rfl⟩
      simpa using hv
    obtain ⟨a,b,ha,hb,he⟩ := ih (hv.query p) (by omega)
    rw [show t+1-n+q=t-n+(q+1) by omega]
    exact ⟨_,_,ha,hb,fun x => (dot_shift p u v x).trans (he x)⟩

theorem Pure.back (hu : Pure A W t u) (hv : Pure A W q v) :
    ∃ b w,dot b b = 1 ∧ Pure A W (t+q) w ∧ ∀ x,dot (u x) (v x) = dot b (w x) := by
  induction hu generalizing q v with
  | start a ha => exact ⟨a,v,ha,by simpa using hv,fun _ => rfl⟩
  | @free t u _ G ih =>
    obtain ⟨H,h⟩ := G.adjoint
    obtain ⟨a,b,ha,hb,he⟩ := ih (hv.free H)
    exact ⟨_,_,ha,hb,fun x => (h _ _).trans (he x)⟩
  | @query t u _ p ih =>
    obtain ⟨a,b,ha,hb,he⟩ := ih (hv.query p)
    rw [show t+1+q=t+(q+1) by omega]
    exact ⟨_,_,ha,hb,fun x => (dot_shift p u v x).trans (he x)⟩

def Transition (enc : X → Cube A) (n t : ℕ) (f : Word X n → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (v : Cube (Fin n × A) → Vec I) (b : Vec I),
    Pure (Fin n × A) I t v ∧ dot b b = 1 ∧ ∀ x,f x = dot b (v (input enc x))

variable {f : Word X n → ℝ}

theorem Transition.pad (h : Transition enc n t f) (ht : t ≤ q) :
    Transition enc n q f := by
  obtain ⟨I,_,a,b,ha,hb,e⟩ := h
  exact ⟨I,inferInstance,a,b,ha.pad ht,hb,e⟩

theorem two_way : Interfere enc n q f ↔ Transition enc n (2*q) f := by
  constructor
  · rintro ⟨I,_,u,v,hu,hv,he⟩
    obtain ⟨a,b,ha,hb,e⟩ := hu.back hv
    rw [two_mul]
    exact ⟨I,inferInstance,b,a,hb,ha,fun x => (he x).trans (e _)⟩
  rintro ⟨I,_,u,b,hu,hb,e⟩
  obtain ⟨v,w,hv,hw,he⟩ := hu.split (Pure.start b hb) (show q ≤ 2*q by omega)
  rw [show 2*q-q+0 = q by omega] at hw
  exact ⟨I,inferInstance,v,w,hv,hw,fun x => by rw [e,dot_comm];exact he _⟩

theorem Transition.bounded (h : Transition enc n t f) (x) : |f x| ≤ 1 := by
  obtain ⟨I,_,u,b,hu,hb,e⟩ := h
  rw [e]
  have ht := dot_bound b (u (input enc x))
  rw [hu.norm,hb] at ht
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem zero_transition (enc : X → Cube A) (n t : ℕ) : Transition enc n t (fun _ => 0) := by
  let a : Vec Bool := fun i => if i then 1 else 0
  let b : Vec Bool := fun i => if i then 0 else 1
  refine ⟨Bool,inferInstance,_,b,(Pure.start a ?_).pad (Nat.zero_le t),?_,?_⟩ <;>simp [a,b,dot]

theorem Transition.opposite (h : Transition enc n t f) : Transition enc n t (fun x => -f x) := by
  obtain ⟨I,_,a,b,ha,hb,e⟩ := h
  refine ⟨I,inferInstance,a,-b,ha,?_,?_⟩
  · simpa [dot] using hb
  intro x;simp [e,dot,Finset.sum_neg_distrib]

theorem Transition.concat {m : ℕ} {g : Word X m → ℝ}
    (h : Transition enc n t f) (k : Transition enc m q g) :
    Transition enc (n+m) (t+q) (join f g) := by
  obtain ⟨I,_,u,c,hu,hc,e⟩ := h
  obtain ⟨J,_,v,d,hv,hd,r⟩ := k
  let a (j : Fin n × A) := (Fin.castAdd m j.1,j.2)
  let b (j : Fin m × A) := (Fin.natAdd n j.1,j.2)
  refine ⟨I × J,inferInstance,_,tensor c d,pure_product (hu.lift a) (hv.lift b),?_,?_⟩
  · rw [dot_product,hc,hd,one_mul]
  intro x
  rw [join,e,r]
  exact (dot_product _ _ _ _).symm

end DirectProduct
