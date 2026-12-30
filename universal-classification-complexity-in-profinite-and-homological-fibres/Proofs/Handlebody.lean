module

public import Proofs.Slide

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open Monoid
variable {Y : Type}

def project (l : List Y) : Closed l →* Base Y :=
  glue (rim l) (fun i => (singleCopy i).comp (kill Y)) (by simp)

@[simp] lemma project_side (l : List Y) (i : Bool) (a : Piece Y) :
    project l (side (rim l) i a) = singleCopy i (kill Y a) := glue_side _ _ _ _ _

lemma project_onto (l : List Y) : Function.Surjective (project l) := by
  intro b
  induction b using Coprod.induction_on with
  | inl a =>
    obtain ⟨x,rfl⟩ := kill_onto _ a
    exact ⟨side _ false x,project_side _ _ _⟩
  | inr a =>
    obtain ⟨x,rfl⟩ := kill_onto _ a
    exact ⟨side _ true x,project_side _ _ _⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨x,rfl⟩ := h₁
    obtain ⟨y,rfl⟩ := h₂
    exact ⟨x*y,map_mul _ _ _⟩

lemma side_induction {A : Type} [Group A] {q : A} (P : Joined q → Prop)
    (ps : ∀ i a, P (side q i a)) (pm : ∀ x y, P x → P y → P (x*y)) (z : Joined q) : P z := by
  induction z using PushoutI.induction_on with
  | of i t => cases i; exact ps false t; exact ps true t
  | base z =>
    rw [← PushoutI.of_apply_eq_base (diagram (seam q) (seam q)) false z]
    exact ps false _
  | mul _ _ h₁ h₂ => exact pm _ _ h₁ h₂

lemma side_boundary {A : Type} [Group A] (q : A) :
    side q false q = side q true q := side_eq (Subgroup.mem_zpowers _) _ _

lemma join_slide {l : List Y} {f : Piece Y →* Piece Y} {z : Piece Y}
    (hf : Function.Surjective f) (he : f (rim l) = MulAut.conj z (rim l)) :
    ∃ b : Closed l →* Closed l, Function.Surjective b ∧
      (∀ a, b (side (rim l) false a) = side (rim l) false (f a)) ∧
      ∀ a, b (side (rim l) true a) = MulAut.conj (side (rim l) false z) (side (rim l) true a) := by
  let L := side (rim l) false
  let R := side (rim l) true
  let p (i : Bool) := if i then (MulAut.conj (L z)).toMonoidHom.comp R else L.comp f
  have hh : p false (rim l) = p true (rim l) := by
    change L (f (rim l)) = MulAut.conj (L z) (R (rim l))
    have := side_boundary (rim l)
    rw [he,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv,this]
  let b := glue (rim l) p hh
  have hb (a) : b (L a) = L (f a) := glue_side _ _ _ _ _
  have hb' (a) : b (R a) = MulAut.conj (L z) (R a) := glue_side _ _ _ _ _
  have hL (a) : L a ∈ b.range := by
    obtain ⟨x,rfl⟩ := hf a
    exact ⟨L x,hb _⟩
  refine ⟨b,?_,hb,hb'⟩
  intro t
  apply side_induction (fun x => x ∈ b.range) _ (fun _ _ => b.range.mul_mem) t
  intro i a
  cases i
  · exact hL a
  · have hR : MulAut.conj (L z) (R a) ∈ b.range := ⟨R a,hb' _⟩
    change R a ∈ b.range
    simpa [MulAut.conj_apply,mul_assoc] using
      b.range.mul_mem (b.range.mul_mem (b.range.inv_mem (hL z)) hR) (hL z)

lemma lift_letter [Finite Y] {i : Y} {l : List Y} (hl : l.Nodup) (hi : i ∈ l) :
    ∃ b : Closed l ≃* Closed l, ∀ x, project l (b x) = twist (FreeGroup.of i) (project l x) := by
  have : Group.IsFinitelyPresented (Closed l) := fp l
  have := generated (Closed l)
  have := residual l hl (by intro h; rw [h] at hi; cases hi)
  obtain ⟨f,z,hf,hk,hz,he⟩ := slide_data hl hi
  obtain ⟨b,hb,h₁,h₂⟩ := join_slide hf he
  refine ⟨MulEquiv.ofBijective b ⟨hopfian b hb,hb⟩,?_⟩
  change ∀ x, project l (b x) = twist _ (project l x)
  apply side_induction
  · intro j a
    cases j
    · rw [h₁,project_side,project_side,← MonoidHom.comp_apply (kill Y) f,hk]
      simp [singleCopy]
    · rw [h₂,MulAut.conj_apply,map_mul,map_mul,map_inv,project_side,project_side,hz]
      simp [singleCopy]
  · intro x y hx hy
    simp only [map_mul,hx,hy]


variable {G B : Type} [Group G] [Group B]

def Lifts (p : G →* Double B) :=
  ∀ v : B, ∃ b : G ≃* G, ∀ x, p (b x) = twist v (p x)

lemma lift_inverse {p : G →* Double B} {v : B} {b : G ≃* G}
    (h : ∀ x, p (b x) = twist v (p x)) (x : G) : p (b.symm x) = twist v⁻¹ (p x) := by
  have hh := h (b.symm x)
  rw [MulEquiv.apply_symm_apply] at hh
  rw [hh]
  exact (DFunLike.congr_fun (twice v) _).symm

lemma twist_product (v w : B) (a : Double B) : twist (v*w) a = twist w (twist v a) := by
  induction a using Coprod.induction_on with
  | inl a => simp
  | inr a => simp [mul_assoc]
  | mul _ _ h₁ h₂ => simp only [map_mul,h₁,h₂]

theorem lifts [Finite Y] {l : List Y} (hl : l.Nodup) (hc : ∀ i, i ∈ l) : Lifts (project l) := by
  intro v
  induction v using FreeGroup.induction_on with
  | one =>
    refine ⟨MulEquiv.refl _,fun x => ?_⟩
    change project l x = twist 1 (project l x)
    generalize project l x = a
    induction a using Coprod.induction_on with
    | inl a => simp
    | inr a => simp
    | mul _ _ h₁ h₂ => rw [map_mul,← h₁,← h₂]
  | of i => exact lift_letter hl (hc i)
  | inv_of _ h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b.symm,lift_inverse hb⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨b,hb⟩ := h₁
    obtain ⟨c,hc⟩ := h₂
    exact ⟨b.trans c,fun x => by rw [MulEquiv.trans_apply,hc,hb,twist_product]⟩

end ProfiniteFibres.Surface
