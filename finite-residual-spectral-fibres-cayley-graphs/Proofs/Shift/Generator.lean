module
public import Proofs.Shift.Parity

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

def scale (k : ℕ) (hk : 0 < k) : Span := ⟨k,hk,k • AddMonoidHom.id _,
  k • AddMonoidHom.id _,fun x => by simp [mul_smul],fun x => by simp [mul_smul]⟩

lemma forces {f : Colour} {u : Bits} (hu : Rich u) (hf : Tail f u)
    {k : ℕ} (hk : 0 < k) (v : Plane) (E : Finset Plane) :
    ∃ t : Plane, (sign f (k • t+v) = 1 ∨ sign f (k • t+v) = -1) ∧
      ∀ w ∈ E, w ≠ v → sign f (k • t+w) = 0 := by
  let C := scale k hk
  obtain ⟨t,h,_⟩ := hu.split C (insert v E) ∅ (C.A v)
  have he := h v (mem_insert_self ..)
  refine ⟨t,?_,fun w hw hn => ?_⟩
  · exact (Or.resolve_right (hf _ he.1) (fun e => e.2 (he.2.mpr rfl))).1
  have hw' := h _ (mem_insert_of_mem hw)
  exact (Or.resolve_left (hf _ hw'.1) (fun e => hn (C.inj (hw'.2.mp e.2)))).1

variable {f g : Colour} {n k : ℕ} {W : Type} [Group W] {u : Bits}
namespace View
variable (U : View f n k W) (V : View g n k W)

lemma unit_pair (hk : 0 < k) (hu : Rich u) (hf : Tail f u) : ∃ m, U.Both V 1 m := by
  let h := k • e₁
  let j := k • e₂
  obtain ⟨t,ht,ht'⟩ := forces hu hf hk 0 {j,-h,j-h}
  obtain ⟨r,hr⟩ := U.translates t
  obtain ⟨c,hc⟩ := U.Together V hk 0 e₁ e₂
  obtain ⟨z,hz,hb⟩ := hc r
  have hj : j ≠ 0 := by simp [j,hk.ne']
  have hh : -h ≠ 0 := by simp [h,hk.ne']
  have hne : j - h ≠ 0 := by simp [j,h,Prod.mk_sub_mk,hk.ne']
  rw [br_strip,hz,hr,zero_add,zero_sub,
    ht' j (by simp) hj,ht' (-h) (by simp) hh,ht' (j-h) (by simp) hne,sub_zero,sub_zero,sub_zero] at hb
  rcases ht with e|e
  · rw [e] at hb; exact ⟨_,hb⟩
  obtain ⟨s,x,y,hs,hx,hy,h₁,h₂,d,d'⟩ := hb
  exact ⟨_,s⁻¹,x⁻¹,y⁻¹,(derivedSeries W 1).inv_mem hs,D₂.inv_mem hx,D₂.inv_mem hy,
    by rw [map_inv,h₁,map_inv],by rw [map_inv,h₂,map_inv],by rw [count_inv f hx,d,e,neg_neg],rfl⟩

end View

end FiniteResidual.Shift
