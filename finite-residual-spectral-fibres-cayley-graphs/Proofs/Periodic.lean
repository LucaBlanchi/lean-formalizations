module
public import Proofs.Axis
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
namespace Area
variable {V R : Type} [AddCommGroup V] [Fintype V] [CommRing R]

def changeRing {S : Type} [CommRing S] (f : R →+* S) : W V R →* W V S where
  toFun g := ⟨g.z,fun t => f (g.A t), fun t => f (g.B t),f g.C⟩
  map_one' := by change _ = unit;apply W.ext <;> simp [show (1:W V R)=unit from rfl,unit] <;> rfl
  map_mul' := by
    intro g h
    change _ = times _ _
    apply W.ext <;> simp [times,center,cross,map_sum]

abbrev Grid (n : ℕ) := ZMod (period n) × ZMod (period n)
variable {n : ℕ}

def signal (d t : Grid n) : ℤ := if t = d then 1 else 0
def pulse (d t : Grid n) := signal d t - signal d (t-(0,1))
def eval (d : Grid n) : P →* W (Grid n) ℤ := lift (fun b =>
  if b then ⟨(0,1),0,0,0⟩ else ⟨(1,0),signal 0,signal d,0⟩)
def bar (n : ℕ) (w : P) : Grid n := ((i w : ZMod (period n)),(j w : ZMod (period n)))

theorem coords (d : Grid n) (w : P) : (eval d w).z = bar n w := by
  unfold bar
  induction w using FreeGroup.induction_on with
  | one => simp [i,j]; rfl
  | of b => cases b <;> simp [eval,i,j,dx,dy]
  | inv_of b h =>
    rw [← zpow_neg_one (of b),i_pow,j_pow,zpow_neg_one,map_inv,offset_inv,h]
    simp
  | mul v w hv hw => simp [hv,hw]

theorem basic (d : Grid n) (t : Grid n) :
    (eval d a).z = 0 ∧ (eval d a).A t = pulse 0 t ∧ (eval d a).B t = pulse d t := by
  have he : eval d X = ⟨(1,0),signal 0,signal d,0⟩ := by simp [eval,X]
  have hf : eval d Y = ⟨(0,1),0,0,0⟩ := by simp [eval,Y]
  rw [a,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,he,hf]
  simp [pulse,sub_eq_add_neg,add_assoc]

theorem pulse_shift (d z t : Grid n) : pulse d (t-z) = pulse (d+z) t := by
  simp only [pulse,signal,sub_right_comm t z (0,1),sub_eq_iff_eq_add]

def shape (x : Grid n) : ℤ := pulse x 0 - pulse x (0,1)
theorem pair (d z : Grid n) : cross 0 (pulse z) (pulse d) = shape (d-z) := by
  simp only [cross,sub_zero]
  have h (t : Grid n) : pulse z t = signal z t - signal (z+(0,1)) t := by
    simp [pulse,signal,sub_eq_iff_eq_add]
  simp_rw [h,sub_mul,sum_sub_distrib]
  have e (u : Grid n) : ∑ t, signal u t * pulse d t = pulse d u := by simp [signal]
  rw [e,e,shape]
  have h0 := pulse_shift d (-z) 0
  have h1 := pulse_shift d (-z) (0,1)
  simp only [sub_neg_eq_add,zero_add,← sub_eq_add_neg,add_comm (0,1) z] at h0 h1
  rw [h0,h1]
end Area
end FiniteResidual
