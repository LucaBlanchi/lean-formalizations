module
public import Proofs.Family

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

theorem response' {n : ℕ} (d : Grid n) (w : P) :
    (Area.eval d (test w)).C = shape (d + bar n w) - shape (d - bar n w) := by
  let f := Area.eval d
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

abbrev step : Plane := (0,1)

def lap (c : Record) (v : Plane) := c v - c (v+step) - (c (v-step) - c v)

lemma rigid (c : Record) (hc : ∀ v, lap c v = 0) : c = 0 := by
  by_contra h
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image c.support Prod.snd
    (Finsupp.support_nonempty_iff.mpr h)
  have he (t : Plane) (ht : v.2 < t.2) : c t = 0 :=
    by_contra fun hn => (ht.not_ge (hm _ (Finsupp.mem_support_iff.mpr hn)))
  have hh := hc (v+step)
  rw [lap,add_sub_cancel_right,he (v+step) (by simp [step]),he (v+step+step) (by simp [step]; omega)] at hh
  exact Finsupp.mem_support_iff.mp hv (by omega)

lemma peak (v b : Plane) : ∀ᶠ n in atTop,
    shape (project n v - project n b) = lap (Finsupp.single b 1) v := by
  filter_upwards [eventually_grid v b,eventually_grid (v+step) b,eventually_grid (v-step) b]
    with n h i j
  have ha : project n (v+step) = project n v + (0,1) := by simp [step,project,Prod.mk_add_mk]
  have hs : project n (v-step) = project n v - (0,1) := by simp [step,project,Prod.mk_sub_mk]
  rw [ha] at i
  rw [hs] at j
  simp only [shape,pulse,signal,sub_self,zero_sub,eq_sub_iff_add_eq,zero_add]
  have H (x : Grid n) : x + project n b = project n v ↔ project n v - x = project n b := by
    rw [sub_eq_iff_eq_add',eq_comm]
  simp only [H,sub_neg_eq_add,eq_comm (a:=project n b),h,i,j,lap,Finsupp.single_apply,eq_comm (a:=b)]

end FiniteResidual.Shift
