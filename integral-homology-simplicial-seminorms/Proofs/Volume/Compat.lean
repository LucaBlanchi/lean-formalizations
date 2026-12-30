module
public import Proofs.Volume.RecursiveGroup

@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open scoped Classical commutatorElement
variable {G : Type} [Group G]

def output (i : ℕ) := if h : (out i).Dom then (out i).get h else 0
lemma output_eq {i d : ℕ} (h : d ∈ out i) : output i = d := by
  obtain ⟨e,he⟩ := h
  rw [output,dite_eq_left e,he]

def label (L i : ℕ) : ℕ → E
  | 0 => peripheral L (output i)
  | 1 => longitude
  | 2 => meridian
  | 3 => u a
  | _+4 => u b

lemma projects {L : ℕ} (projG : F →* G) (f : ℕ → E →* G)
    (h : ∀ i j, j < 5 → projG (FreeGroup.mk (slot j i)) = f i (label L i j)) :
    ∃ r : K L →* G, ∀ i j, j < 5 → r (pin L j i) = f i (label L i j) := by
  have he (v w : W) : projG (FreeGroup.mk (equation v w)) = 1 ↔
      projG (FreeGroup.mk v) = projG (FreeGroup.mk w) := by
    rw [equation,← FreeGroup.mul_mk,← FreeGroup.inv_mk,map_mul,map_inv,mul_inv_eq_one]
  have ok : ∀ w ∈ rel L, projG (FreeGroup.mk w) = 1 := by
    rintro w ⟨i,rfl|⟨d,hd,z⟩⟩
    · rw [commW_eval,map_commutatorElement,h i 0 (by decide),h i 1 (by decide),← map_commutatorElement,
        label,label,peripheral,commutatorElement_eq_one_iff_commute.mpr (commute_tc.pow_left _),map_one]
    have h₀ := h i 0 (by decide)
    have h₁ := h i 1 (by decide)
    have h₂ := h i 2 (by decide)
    have h₃ := h i 3 (by decide)
    have h₄ := h i 4 (by decide)
    rcases z with rfl|rfl|rfl|rfl
    · rw [he]
      simp only [← FreeGroup.mul_mk,map_mul,h₂,h₃,h₄,label]
      simp only [← map_mul (f i)]
      exact congrArg (f i) (by rw [commute_twist,φa,fa,map_mul,map_mul])
    · rw [he]
      simp only [← FreeGroup.mul_mk,map_mul,h₂,h₃,h₄,label]
      simp only [← map_mul (f i)]
      exact congrArg (f i) (by rw [commute_twist,φb,fb,map_mul])
    · rw [he,read_pow,map_pow,h₀,h₂,label,label,output_eq hd,peripheral,map_pow]
    · rw [he,commW_eval,map_commutatorElement,h₁,h₃,h₄,label,label,label,
        ← map_commutatorElement,← map_commutatorElement]
      rfl
  have ker : Subgroup.normalClosure (FreeGroup.mk '' rel L) ≤ projG.ker :=
    Subgroup.normalClosure_le_normal (by rintro _ ⟨w,hw,rfl⟩;exact ok w hw)
  exact ⟨QuotientGroup.lift _ projG ker,h⟩

end ZeroSeminorm.Vol
