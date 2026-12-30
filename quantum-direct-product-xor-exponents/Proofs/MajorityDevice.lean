module

public import Proofs.MajorityCertificate
public import Proofs.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A clock for all inputs of odd length, and restriction to the two
central layers for the obstruction. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Majority
open Finset Layers Clock
open scoped Classical
variable {n h : ℕ}

def bits (x : Cube (Fin n)) := univ.filter (fun i => x i = true)

def sign (x : Cube (Fin n)) : ℝ := if (bits x).card ≤ n/2 then 1 else -1

theorem sign_sq (x : Cube (Fin n)) : sign x * sign x = 1 := by unfold sign;split <;>norm_num

def state (h : ℕ) (x : Cube (Fin n)) :=
  if (bits x).card ≤ h then small h (bits x) else large h (bits x)

theorem norm_le (hn : 2*h+1=n) (x : Cube (Fin n)) :
    dot (state h x) (state h x) ≤ h+1 := by
  unfold state
  split
  next hs => exact small_norm hn hs
  next hs => exact large_norm (lt_of_not_ge hs)

theorem marked (hn : 2*h+1=n) (x : Cube (Fin n)) :
    phaseMem (fun p : Space n => some p.1) x (state h x) = sign x • state h x := by
  ext ⟨i,R⟩
  simp only [phaseMem,state,sign,show n/2=h by omega,Pi.smul_apply,smul_eq_mul,phase]
  have hi : i ∈ bits x ↔ x i=true := by simp [bits]
  cases hx : x i <;>simp <;> split <;>simp_all [small,large]

theorem state_equation (hn : 2*h+1=n) (x y : Cube (Fin n)) :
    sign x * sign y + dot (state h x) (state h y) =
      1 + dot (phaseMem (fun p : Space n => some p.1) x (state h x))
        (phaseMem (fun p : Space n => some p.1) y (state h y)) := by
  rw [marked hn,marked hn,dot_scale,scale_right]
  simp only [sign,state,show n/2=h by omega]
  by_cases hx : (bits x).card ≤ h <;>by_cases hy : (bits y).card ≤ h <;>simp [hx,hy]
  · rw [overlap hx (lt_of_not_ge hy)];ring
  rw [dot_comm,overlap hy (lt_of_not_ge hx)];ring

theorem device (hn : 2*h+1=n) :
    ∃ d : Vec (Cube (Fin n)),(∀ x,0 ≤ d x) ∧ (∀ x,d x ≤ h+1) ∧ Nonempty (Timed id sign d) := by
  let j (p : Space n) := some p.1
  let a := fun x => joinPort 1 (phaseMem j x (state h x))
  let b := fun x : Cube (Fin n) => joinPort (sign x) (state h x)
  have eg : gram a = gram b := by
    funext x y
    simp only [gram,a,b,join_dot,one_mul]
    exact (state_equation hn x y).symm
  obtain ⟨G,hG⟩ := align a b eg
  let S := fun x => atGate j G x
  have base (x) : (S x).act (1,state h x) = (sign x,state h x) := congrArg separatePort (hG x)
  choose u hu he hc using fun x => (S x).reduce (base x)
  exact ⟨fun x => dot (u x) (u x),fun x => dot_nonneg _,
    fun x => (hc x).trans (norm_le hn x),⟨⟨fromGate id j G,S,fun _ _ _ => rfl,
      fun x => Classical.choice ((S x).jets (he x) (hu x) rfl (sign_sq x))⟩⟩⟩

theorem central_sign (hn : 2*h+1=n) (x : Label n h) : sign (code x) = target x := by
  unfold sign target
  cases hx : x.1
  · have he : bits (code x) = x.2.val := by ext;simp [bits,code,hx]
    rw [he,x.2.property];simp [show h ≤ n/2 by omega]
  have he : bits (code x) = x.2.valᶜ := by ext;simp [bits,code,hx]
  rw [he,card_compl,x.2.property,Fintype.card_fin];simp [show ¬ n-h ≤ n/2 by omega]

theorem obstruction (hn : 2*h+1=n) (hh : 0 < h) :
    cubicObstruction (id : Cube (Fin n) → Cube (Fin n)) sign ((n+1:ℝ)/2) := by
  have he := layer_obstruction (show 1+2*h=n by omega) (by decide) hh
  apply cubicObstruction.restrict (sub:=code (n:=n) (h:=h))
  rw [show (sign ∘ (code (n:=n) (h:=h))) = target from funext (central_sign hn)]
  rw [show ((n:ℝ)+1)/2 = exponent 1 h by unfold exponent;rw [← hn];push_cast;ring]
  exact he

end DirectProduct.Majority
