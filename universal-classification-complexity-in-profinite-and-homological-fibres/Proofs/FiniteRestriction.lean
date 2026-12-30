module

public import Proofs.Origin

@[expose] public noncomputable section

namespace ProfiniteFibres.Euler
open Classical
variable {G H : Type} [Group G] [Group H]

lemma Detects.retract (h : Detects H) (p : G →* H) (s : H →* G)
    (hs : ∀ x, p (s x) = x) : Detects G := by
  obtain ⟨c,hc,he,hn⟩ := h
  refine ⟨fun x y => c (p x) (p y),fun _ _ => hc _ _,fun x y z => ?_,?_⟩
  · simp only [map_mul,he]
  rintro ⟨f,hf⟩
  apply hn
  exact ⟨f ∘ s,fun x y => by simpa [hs] using hf (s x) (s y)⟩

variable (U : Subgroup G)

def rep (i : G ⧸ U) := Quotient.out i

lemma rep_eq (i : G ⧸ U) : QuotientGroup.mk (s:=U) (rep U i) = i := Quotient.out_eq _

def coset (x : G) (i : G ⧸ U) : U :=
  ⟨(rep U (x • i))⁻¹ * (x * rep U i),QuotientGroup.eq.mp
    (by rw [rep_eq]; exact congrArg (x • ·) (rep_eq U i).symm)⟩

lemma coset_eq (x : G) (i : G ⧸ U) :
    rep U (x • i) * (coset U x i).val = x * rep U i :=
  mul_inv_cancel_left _ _

lemma coset_mul (x y : G) (i : G ⧸ U) :
    coset U (x*y) i = coset U x (y • i) * coset U y i := by
  apply Subtype.ext; simp [coset,mul_smul,mul_assoc]

lemma shifted {c : G → G → ℝ} (hc : ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z))
    (f : U → ℝ) (hf : ∀ x y : U, c x.val y.val = f (x*y) - f x - f y) :
    ∃ F : G → (G ⧸ U) → ℝ, ∀ x y i, c x y = F (x*y) i - F x (y • i) - F y i := by
  let F (x : G) (i : G ⧸ U) := f (coset U x i) - c x (rep U i) +
    c (rep U (x • i)) (coset U x i).val
  refine ⟨F,?_⟩
  intro x y i
  have a := hc x y (rep U i)
  have b := hc x (rep U (y • i)) (coset U y i).val
  have d := hc (rep U (x • y • i)) (coset U x (y • i)).val (coset U y i).val
  rw [coset_eq] at b d
  rw [← Subgroup.coe_mul,← coset_mul,← mul_smul] at d
  have e := hf (coset U x (y • i)) (coset U y i)
  rw [← coset_mul] at e
  unfold F; rw [← mul_smul]; linarith

lemma Detects.restrict (h : Detects G) [U.FiniteIndex] : Detects U := by
  obtain ⟨c,hc,he,hn⟩ := h
  refine ⟨fun x y => c x.val y.val,fun _ _ => hc _ _,fun _ _ _ => he _ _ _,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨F,hF⟩ := shifted U he f hf
  let _ := Fintype.ofFinite (G ⧸ U)
  let d : ℝ := Fintype.card (G ⧸ U)
  have hd : d ≠ 0 := by unfold d; positivity
  apply hn
  refine ⟨fun x => (∑ i, F x i) / d,?_⟩
  intro x y
  have ha := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hF x y i)
  have hb : (∑ i, F x (y • i)) = ∑ i, F x i := Equiv.sum_comp (MulAction.toPerm y) (F x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_sub_distrib,
    Finset.sum_sub_distrib,hb] at ha
  dsimp only
  rw [← sub_div,← sub_div,eq_div_iff hd,mul_comm]
  exact ha

end ProfiniteFibres.Euler
