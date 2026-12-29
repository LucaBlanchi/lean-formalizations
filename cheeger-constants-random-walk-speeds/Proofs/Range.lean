module
public import Proofs.Cheeger
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Prod
@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical

def cost (S F : Finset G) := ∑ s ∈ S, outside s F

def GoodMark (S : Finset G) :=
  1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤

def Sharp (S : Finset G) (h : ℝ) :=
  (∀ F, h * (F.card : ℝ) ≤ cost S F) ∧
  ∀ ε : ℝ, 0 < ε → ∃ F, F.Nonempty ∧ cost S F ≤ (h+ε) * (F.card : ℝ)

def Realized (d : ℕ) (h : ℝ) :=
  ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = d ∧ Sharp S h

theorem Realized.four (h : ℝ) (lo : 1 ≤ h) (hi : h ≤ 2) : Realized 4 h := by
  obtain ⟨H,inst,t,a,⟨t1,a1,tt,aa,ta,tai,gen⟩,he⟩ := realize (h/4) (by linarith) (by linarith)
  have itt : t⁻¹ ≠ a := fun e => tai (by rw [← e,inv_inv])
  have ita : t⁻¹ ≠ a⁻¹ := fun e => ta (inv_injective e)
  let S : Finset H := {t,t⁻¹,a,a⁻¹}
  have eq (F : Finset H) : cost S F = boundary t a F := by
    simp [S,cost,tt,ta,tai,itt,ita,aa,boundary,add_assoc]
  refine ⟨H,inst,S,⟨by simp [S,t1,a1,Ne.symm t1,Ne.symm a1],?_,?_⟩,
    by simp [S,tt,ta,tai,itt,ita,aa],?_,?_⟩
  · intro s hs
    simp only [S,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl <;> simp [S]
  · apply top_unique
    rw [← gen]
    exact Subgroup.closure_mono (by intro x; simp [S]; tauto)
  · intro F
    rcases eq_empty_or_nonempty F with rfl|hf
    · simp [cost,outside]
    rw [eq]
    have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * (F.card : ℝ))).mp
      (he.1 (show boundary t a F / (4 * F.card) ∈ _ from ⟨F,hf,rfl⟩))]
  intro ε pos
  by_contra! hno
  have he' : (h+ε)/4 ≤ h/4 := by
    apply he.2
    rintro _ ⟨F,hf,rfl⟩
    have pos' : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hf
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← eq]; linarith [hno F hf]
  linarith

theorem Realized.zero (d : ℕ) : Realized d 0 := by
  let : Fintype (Multiplicative (ZMod (d+1))) := inferInstanceAs (Fintype (ZMod (d+1)))
  let S : Finset (Multiplicative (ZMod (d+1))) := univ.erase 1
  refine ⟨Multiplicative (ZMod (d+1)),inferInstance,S,⟨by simp [S],fun s hs => by simpa [S] using hs,?_⟩,?_,?_,?_⟩
  · apply top_unique
    intro x _
    by_cases h : x = 1
    · exact h.symm ▸ (Subgroup.one_mem _)
    exact Subgroup.subset_closure (by simp [S,h])
  · rw [show S = _ from rfl,card_erase_of_mem (mem_univ _),card_univ]
    change Fintype.card (ZMod (d+1)) - 1 = d; simp [ZMod.card]
  · intro F; rw [zero_mul]; exact sum_nonneg fun s _ => by unfold outside; positivity
  intro ε pos
  exact ⟨univ,univ_nonempty,by simp [cost,outside]; positivity⟩

end Cheeger
