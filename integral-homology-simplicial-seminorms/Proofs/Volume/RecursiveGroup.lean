module
public import Proofs.Volume.Relations
public import Proofs.Volume.Extend
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open FreeGroup
open scoped commutatorElement

abbrev K (L : ℕ) := PresentedGroup (mk '' rel L)
abbrev proj (L : ℕ) : F →* K L := PresentedGroup.mk _
def pin (L j i : ℕ) := proj L (mk (slot j i))

variable {L i d : ℕ}
lemma commutes (L i : ℕ) : Commute (pin L 0 i) (pin L 1 i) := by
  have h : proj L (mk (commW (slot 0 i) (slot 1 i))) = 1 :=
    PresentedGroup.one_of_mem ⟨_,⟨i,Or.inl rfl⟩,rfl⟩
  rw [commW_eval,map_commutatorElement] at h
  exact commutatorElement_eq_one_iff_commute.mp h

lemma impose (hh : d ∈ out i) {w v : W} (h : extra L i d (equation w v)) :
    proj L (mk w) = proj L (mk v) := by
  have e : proj L (mk (equation w v)) = 1 :=
    PresentedGroup.one_of_mem ⟨_,⟨i,Or.inr ⟨_,hh,h⟩⟩,rfl⟩
  rwa [equation,← mul_mk,← inv_mk,_root_.map_mul,_root_.map_inv,mul_inv_eq_one] at e

def peripheral (L d : ℕ) := meridian ^ (L*(d+1)+1)

theorem realize_pin (L : ℕ) (hh : d ∈ out i) :
    ∃ r : E →* K L, r meridian = pin L 2 i ∧ r (u a) = pin L 3 i ∧
      r (u b) = pin L 4 i ∧ r (peripheral L d) = pin L 0 i ∧ r longitude = pin L 1 i := by
  obtain ⟨r,ht,ha,hb⟩ := extend (pin L 2 i) (pin L 3 i) (pin L 4 i)
    (by
      simpa only [pin,← mul_mk,_root_.map_mul] using
        impose (L:=L) hh (w:=slot 2 i ++ slot 3 i)
          (v:=slot 3 i ++ slot 4 i ++ slot 3 i ++ slot 2 i) (Or.inl rfl))
    (by
      simpa only [pin,← mul_mk,_root_.map_mul] using
        impose (L:=L) hh (w:=slot 2 i ++ slot 4 i)
          (v:=slot 4 i ++ slot 3 i ++ slot 2 i) (Or.inr (Or.inl rfl)))
  refine ⟨r,ht,ha,hb,?_,?_⟩
  · rw [peripheral,_root_.map_pow,ht]
    have h := impose (L:=L) hh (w:=slot 0 i) (v:=repeatW (slot 2 i) (L*(d+1)+1))
      (Or.inr (Or.inr (Or.inl rfl)))
    rw [read_pow,_root_.map_pow] at h
    exact h.symm
  have h := impose (L:=L) hh (w:=slot 1 i) (v:=commW (slot 3 i) (slot 4 i))
    (Or.inr (Or.inr (Or.inr rfl)))
  rw [commW_eval,map_commutatorElement] at h
  change r (u ⁅a,b⁆) = _
  rw [map_commutatorElement,map_commutatorElement,ha,hb]
  exact h.symm

end ZeroSeminorm.Vol
