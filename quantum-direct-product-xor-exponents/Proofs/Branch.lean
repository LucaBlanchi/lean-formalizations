module

public import Proofs.SlackSample
public import Proofs.Mixture
import Mathlib.Tactic.Linarith

/-! Conditional execution and uncomputation, paying exactly two preparations
of a sample in addition to the largest continuation budget. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers
open scoped Classical
variable {X A I : Type} [Fintype I] [Fintype A] {W : I → Type} [∀ i,Fintype (W i)]
    {k q t : ℕ} {a : Cube A → Vec I}

def pack (a : Vec I) (v : ∀ i,Vec (W i)) : Vec (I ⊕ Σ i,W i) :=
  Sum.elim 0 (bundle a v)

theorem pack_dot (a b : Vec I) (u v : ∀ i,Vec (W i)) :
    dot (pack a u) (pack b v) = ∑ i,a i*b i*dot (u i) (v i) := by
  rw [pack,pack,dot_join,bundle_dot,zero_dot,zero_add]

theorem pack_pure (ha : Pure A I t a) (v : ∀ i,Cube A → Vec (W i))
    (h : ∀ i,Pure A (W i) q (v i)) :
    Pure A (I ⊕ Σ i,W i) (t+q) (fun x => pack (a x) (fun i => v i x)) := by
  induction q generalizing v with
  | zero =>
    let w := fun x => pack (a x) (fun i => v i x)
    let u := fun x => Sum.elim (a x) (0 : Vec (Σ i,W i))
    have he : gram u = gram w := by
      funext x y
      simp only [gram,w,u,pack_dot,dot_join,dot_zero,add_zero]
      exact sum_congr rfl fun i _ => by rw [(h i).constant_zero rfl x y,(h i).norm,mul_one]
    obtain ⟨G,hG⟩ := align u w he
    rw [show (fun x => pack (a x) (fun i => v i x)) = (fun x => G.act (u x)) from (funext hG).symm]
    exact (ha.expand _).free G
  | succ q ih =>
    choose u p G hu he using fun i => (h i).last (q:=q) rfl
    let j : (I ⊕ Σ i,W i) → Option A := Sum.elim (fun _ => none) (fun k => p k.1 k.2)
    let b := fun x => pack (a x) (fun i => u i x)
    let w := fun x => pack (a x) (fun i => v i x)
    have hx (x) : shift j b x = pack (a x) (fun i => shift (p i) (u i) x) := by
      ext k
      cases k <;>simp [shift,j,b,pack,bundle,mul_left_comm]
    have eg : gram (shift j b) = gram w := by
      funext x y
      simp only [gram,hx,w,pack_dot,he,Gate.preserve]
    obtain ⟨H,hH⟩ := align (shift j b) w eg
    rw [show (fun x => pack (a x) (fun i => v i x)) = (fun x => H.act (shift j b x))
      from (funext hH).symm]
    exact ((ih u hu).query j).free H

theorem Sample.branch {enc : X → Cube A} (S : Sample enc k t) {f : S.Out → Word X k → ℝ}
    (h : ∀ i,Transition enc k q (f i)) :
    Transition enc k (2*t+q) (fun w => ∑ i,S.prob w i*f i w) := by
  choose J inst v b hv hb he using h
  have h₁ := pack_pure S.pure v hv
  have h₂ := pack_pure S.pure (fun i _ => b i) (fun i => Pure.start (b i) (hb i))
  obtain ⟨u,z,hu,hz,e⟩ := h₂.back h₁
  rw [show 2*t+q=t+0+(t+q) by omega]
  refine ⟨_,inferInstance,z,u,hz,hu,fun w => ?_⟩
  rw [←e,pack_dot]
  simp only [prob,sq,he]

end DirectProduct.Counting
