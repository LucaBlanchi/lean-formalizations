module
public import Proofs.Periodic
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset
namespace Area
variable {n : ℕ} {r s : Bits}

def slot (n : ℕ) := n + 1
def pt (r : Bits) (n : ℕ) : Grid n := (m n, ((m n * u r (slot n) : ℤ) : ZMod (period n)))
def mark (r : Bits) (n : ℕ) := eval (pt r n)
def readZ (r : Bits) (n : ℕ) (w : P) := (mark r n w).C

theorem read_mul (r : Bits) (n : ℕ) {w : P} (hw : w ∈ D₂) (v : P) :
    readZ r n (w*v) = readZ r n w + readZ r n v := by
  unfold readZ
  rw [map_mul,second _ w hw,center]
  simp [axis,cross]

theorem read_inv (r : Bits) (n : ℕ) {w : P} (hw : w ∈ D₂) :
    readZ r n w⁻¹ = -readZ r n w := by
  unfold readZ
  rw [map_inv,second _ w hw,←axis_neg,axis_val,axis_val]

theorem read_cj (r : Bits) (n : ℕ) {w : P} (hw : w ∈ D₂) (z : P) :
    readZ r n (cj z w) = readZ r n w := by
  unfold readZ cj
  rw [map_mul,map_mul,map_inv,second _ w hw,← (central _ _).eq,mul_inv_cancel_right]

theorem response (r : Bits) (n : ℕ) (w : P) : readZ r n (test w) =
    shape (pt r n + bar n w) - shape (pt r n - bar n w) := by
  let d := pt r n
  let f := eval d
  have ha : (f a).z = 0 := (basic d 0).1
  have hx : (f a).A = pulse 0 := funext (fun t => (basic d t).2.1)
  have hy : (f a).B = pulse d := funext (fun t => (basic d t).2.2)
  have h1 : (f w*f a*(f w)⁻¹).A = pulse (bar n w) := by
    funext t
    rw [(conjugate (h:=f w) ha t).1,hx,coords,pulse_shift,zero_add]
  have h2 : (f w*f a*(f w)⁻¹).B = pulse (d+bar n w) := by
    funext t
    rw [(conjugate (h:=f w) ha t).2,hy,coords,pulse_shift]
  change (f ⁅a,w*a*w⁻¹⁆).C = _
  rw [map_commutatorElement,map_mul,map_mul,map_inv,area_comm ha (by simp [ha]),axis_val,
    hx,hy,h1,h2,pair,pair,sub_zero]

theorem shape_zero {x : Grid n} (h : x.1 ≠ 0) : shape x = 0 := by
  have hh (z : Grid n) (hz : z.1 = 0) : signal x z = 0 := by
    have ne : z ≠ x := by rintro rfl; contradiction
    simp [signal,ne]
  simp [shape,pulse,hh _ (show (0:Grid n).1 = 0 from rfl),hh (0,1) rfl,hh (0,-1) rfl]
end Area
end FiniteResidual
