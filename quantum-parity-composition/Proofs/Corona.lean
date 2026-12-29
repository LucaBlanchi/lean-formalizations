module
public import Proofs.Evaluate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The signed pseudo-distribution with a single negative atom, realized by reflections. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe

abbrev count (A : Type) [Fintype A] : ℝ := Fintype.card (Cube A)
abbrev top (A : Type) : Cube A := fun _ => true
def chi (A : Type) [Fintype A] : Vec (Cube A) := fun x => sign (parity A x)
def alpha (A : Type) [Fintype A] : ℝ := count A / (count A - 1)
def correction (A : Type) [Fintype A] : Vec (Cube A) :=
  (count A - 1)⁻¹ • (chi A (top A) • chi A - count A • basis (top A))
def encode (h : Vec (Cube A)) := h + h (top A) • correction A
def charge (A : Type) [Fintype A] : Vec (Cube A) := 1 - alpha A • basis (top A)

theorem corr_test {h : Vec (Cube A)} (hh : h ∈ low A (Fintype.card A)) :
    inner (correction A) h = -(alpha A * h (top A)) := by
  have he : inner (chi A) h = 0 := parity_orthogonal hh le_rfl
  simp only [correction,scale_left,sub_left,he,basis_left,alpha]
  ring

theorem corr_square (hc : 2 ≤ Fintype.card A) :
    inner (correction A) (correction A) = alpha A := by
  have e : inner (chi A) (chi A) = count A := by simp [inner,chi,count]
  have z : chi A (top A) * chi A (top A) = 1 := sign_mul _
  have nz : count A - 1 ≠ 0 := by
    have h : 1 < count A := by
      unfold count
      exact_mod_cast (show 1 < Fintype.card (Cube A) from by
        unfold Cube; rw [Fintype.card_fun,Fintype.card_bool]; exact one_lt_pow₀ (by decide) (by omega))
    linarith
  simp only [correction,scale_left,scale_right,sub_left,sub_right,e,basis_left,basis_right,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul,z,alpha]
  rw [show basis (top A) (top A) = 1 from by simp [basis]]
  field_simp
  ring

theorem gram (hc : 2 ≤ Fintype.card A) {f g : Vec (Cube A)}
    (hf : f ∈ low A (Fintype.card A)) (hg : g ∈ low A (Fintype.card A)) :
    inner (encode f) (encode g) = inner (charge A) (f*g) := by
  have h : inner (1:Vec (Cube A)) (f*g) = inner f g := by simp [inner]
  simp only [encode,add_left,add_right,scale_left,scale_right,corr_test hg,corr_square hc,
    symm f (correction A),corr_test hf,charge,sub_left,h,basis_left,Pi.mul_apply]
  ring

def twist (i : A) (h : Vec (Cube A)) : Vec (Cube A) := fun x => sign (x i)*h x
def fixedSpace (i : A) : Submodule ℝ (Vec (Cube A)) where
  carrier := {u | ∀ x, x i = true → u x = 0} ∩ {u | inner (chi A) u = 0}
  add_mem' := by
    intro x y h g
    exact ⟨fun z e => by simp [h.1 z e,g.1 z e],by simp [show inner (chi A) x = 0 from h.2,show inner (chi A) y = 0 from g.2]⟩
  zero_mem' := ⟨fun _ _ => rfl,zero_right _⟩
  smul_mem' := by
    intro c x h
    exact ⟨fun z e => by simp [h.1 z e],by simp [show inner (chi A) x = 0 from h.2]⟩

def reflect (i : A) : Op (Cube A) := (2:ℝ) • proj (fixedSpace i) - LinearMap.id

theorem adj (i : A) (x y : Vec (Cube A)) : inner (reflect i x) y = inner x (reflect i y) := by
  simp [reflect,proj_adj]

theorem invol (i : A) (x : Vec (Cube A)) : reflect i (reflect i x) = x := by
  simp only [reflect,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,map_smul,proj_fixed (proj_mem _ _)]
  ext;simp;ring

theorem honest (i : A) {h : Vec (Cube A)}
    (a : h ∈ low A (Fintype.card A)) (b : twist i h ∈ low A (Fintype.card A)) :
    reflect i (encode h) = encode (twist i h) := by
  have g : h+twist i h ∈ fixedSpace i := by
    refine ⟨fun x e => by simp [twist,e],?_⟩
    change inner (chi A) (h+twist i h) = 0
    exact parity_orthogonal (Submodule.add_mem _ a b) le_rfl
  have e : (2:ℝ) • proj (fixedSpace i) (encode h) = h + twist i h := by
    apply ext_inner
    intro v
    rw [scale_left,proj_adj,← proj_test g v]
    let w := proj (fixedSpace i) v
    have hw : w ∈ fixedSpace i := proj_mem _ _
    have c : inner (correction A) w = 0 := by
      simp only [correction,scale_left,sub_left,show inner (chi A) w = 0 from hw.2,basis_left,hw.1 (top A) rfl]
      ring
    have s : inner (twist i h) w = inner h w := by
      refine sum_congr rfl fun x _ => ?_
      cases hx : x i
      · simp [twist,hx]
      · simp [hw.1 x hx]
    change 2 * inner (encode h) w = inner (h+twist i h) w
    rw [encode,add_left,scale_left,c,add_left,s];ring
  rw [reflect,LinearMap.sub_apply,LinearMap.smul_apply,e,LinearMap.id_apply,encode,encode,
    show twist i h (top A) = -h (top A) from by simp [twist,top],neg_smul]
  abel

end Probe
end ParityComposition
