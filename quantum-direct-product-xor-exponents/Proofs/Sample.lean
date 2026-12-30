module

public import Proofs.PathGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sample of a letter average, obtained from a single smooth time history. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers Clock
open scoped Classical
variable {X A I : Type} [Fintype I] {k t L : ℕ} {u : Cube A → Vec I} {b : Vec I}

structure Sample (enc : X → Cube A) (k t : ℕ) where
  Out : Type
  [finite : Fintype Out]
  v : Cube (Fin k × A) → Vec Out
  pure : Pure (Fin k × A) Out t v
  value : Vec Out

attribute [instance] Sample.finite

def Sample.prob {enc : X → Cube A} (S : Sample enc k t) (w : Word X k) (i : S.Out) :=
  (S.v (input enc w) i)^2

theorem Sample.law {enc : X → Cube A} (S : Sample enc k t) (w : Word X k) :
    DirectProduct.law (S.prob w) :=
  ⟨fun _ => sq_nonneg _,by simp only [prob,sq];exact S.pure.norm _⟩

theorem history_pure (hu : Pure A I t u) (hb : ∀ i,b i*b i=1) (hL : 2 ≤ L) :
    Pure A (Fin (length L) × I) ((13*t)*L) (fun x => inputState L (orbit b (u x))) := by
  let a := gain L • samples (length L) (packet L 0)
  have he : dot a a=1 := by
    unfold a;rw [dot_scale,scale_right,←mul_assoc,←sq,samples_power,(gain_spec hL).1]
  have hv (i : Fin (length L)) :
      Pure A I ((13*t)*L) (fun x => orbit b (u x) i) := by
    refine (orbit_pure hu hb _).pad ?_
    have hi : i.val < 6*L+1 := i.isLt
    have hh := Nat.mul_le_mul_right t (show 1+2*i.val ≤ 13*L by omega)
    nlinarith
  convert stack_pure a he (fun i x => orbit b (u x) i) hv using 1
  ext x j
  simp [inputState,history,stack,a,mul_assoc]

def average (g : Vec X) (w : Word X k) := (∑ i,g (w i))/(k:ℝ)

theorem sample [Fintype X] [Fintype A] {enc : X → Cube A} (hi : Function.Injective enc)
    (g : Vec X) (hg : ∀ x,|g x| ≤ 1) (hk : 0 < k) (hL : 2 ≤ L) :
    ∃ S : Sample enc k ((13*Fintype.card A)*L),∀ w,
      |∑ i,S.prob w i*(S.value i-average g w)| ≤ 7*firstErr L ∧
      (∑ i,S.prob w i*(S.value i-average g w)^2) ≤ 7*secondErr L (average g w) := by
  obtain ⟨I,_,v,b,hv,hb,he⟩ := probe hi g hg hk
  obtain ⟨G,f,hf⟩ := observe (path_self (I:=I) (N:=length L))
  refine ⟨⟨_,_,(history_pure hv hb hL).free G,f⟩,fun w => ?_⟩
  let x := input enc w
  have ht : Track (orbit b (v x)) (average g w) := by
    rw [show average g w=dot (v x) (Layers.diag b (v x)) from (he w).symm]
    exact orbit_track (hv.norm _) hb
  have hh := ht.read hL
  have hw := hf (inputState L (orbit b (v x))) (average g w)
  change |∑ i,(G.act (inputState L (orbit b (v x))) i)^2*(f i-average g w)| ≤ _ ∧
    (∑ i,(G.act (inputState L (orbit b (v x))) i)^2*(f i-average g w)^2) ≤ _
  rw [hw.1,hw.2];exact hh

end DirectProduct.Counting
