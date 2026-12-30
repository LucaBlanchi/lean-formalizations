module

public import Proofs.Fixed

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street Multiplicative

variable {α ι J H L : Type} [Group H] [Group L]

structure Frame (b : ι → H) : Prop where
  inj : Function.Injective b
  sym : Sym b
  ne : ∀ i, b i ≠ 1

omit [Group H] [Group L] in
lemma both_inj {b : ι → H} {c : J → L} (hb : Function.Injective b) (hc : Function.Injective c) :
    Function.Injective (both b c) :=
  fun _ _ e => Prod.ext (hb (Prod.mk.inj e).1) (hc (Prod.mk.inj e).2)

lemma both_sym {b : ι → H} {c : J → L} (hb : Sym b) (hc : Sym c) :
    Sym (both b c) := by
  rintro ⟨i,j⟩
  obtain ⟨k,e⟩ := hb i
  obtain ⟨l,r⟩ := hc j
  exact ⟨(k,l),Prod.ext e r⟩

lemma grid_frame (m : ℕ) [NeZero m] : Frame (grid m) := by
  have inj : Function.Injective sign := by
    intro i j e
    have := congrArg toAdd e
    cases i <;> cases j <;> simp [sign] at *
  have sym : Sym sign := by
    intro i
    exact ⟨!i,by cases i <;> rfl⟩
  constructor
  · unfold grid
    repeat' first | apply both_inj | exact inj | exact Function.injective_id
  · unfold grid
    repeat' first | apply both_sym | exact sym
    exact fun i => ⟨i⁻¹,rfl⟩
  intro i e
  have eq : sign i.1 = 1 := congrArg Prod.fst e
  have := congrArg toAdd eq
  cases h : i.1 <;> simp [sign,h] at this

variable {b : ι → H} {g : α → L}
theorem action_frame (hb : Frame b) (hg : Frame g) : Frame (act b g) := by
  have r (p : ι × Bit × Bit) : (act b g (.inr p)).right = b p.1 := rfl
  have l (a : α) : (act b g (.inl a)).right = 1 := rfl
  have l1 (a : α) : ((act b g (.inl a)).left 1).1 = g a := by simp [act]
  have r1 (i c d) : ((act b g (.inr (i,c,d))).left 1).2 = c := by simp [act,Ne.symm (hb.ne i)]
  have r2 (i c d) : ((act b g (.inr (i,c,d))).left (b i)).2 = d := by simp [act,hb.ne i]
  constructor
  · intro p q e
    have eq := congrArg RegularWreathProduct.right e
    cases p with
    | inl a =>
      cases q with
      | inl d => exact congrArg Sum.inl (hg.inj (by rw [← l1,← l1,e]))
      | inr j => exact False.elim (hb.ne j.1 eq.symm)
    | inr i =>
      cases q with
      | inl _ => exact False.elim (hb.ne i.1 eq)
      | inr j =>
        rcases i with ⟨i,a,c⟩
        rcases j with ⟨j,d,f⟩
        obtain rfl : i = j := hb.inj eq
        have h1 : a = d := by rw [← r1 i a c,← r1 i d f,e]
        have h2 : c = f := by rw [← r2 i a c,← r2 i d f,e]
        rw [h1,h2]
  · intro p
    cases p with
    | inl a =>
      obtain ⟨c,e⟩ := hg.sym a
      refine ⟨.inl c,eq_inv_of_mul_eq_one_right ?_⟩
      refine RegularWreathProduct.ext (funext fun z => ?_) (by simp [l])
      change (act b g (.inl a)).left z * (act b g (.inl c)).left
        ((act b g (.inl a)).right⁻¹*z) = 1
      simp only [inv_one,one_mul,act,e]
      split <;> exact Prod.ext (by simp) (by simp)
    | inr p =>
      rcases p with ⟨i,c,d⟩
      obtain ⟨j,e⟩ := hb.sym i
      refine ⟨.inr (j,d⁻¹,c⁻¹),eq_inv_of_mul_eq_one_right ?_⟩
      refine RegularWreathProduct.ext (funext fun z => ?_) (by simp [r,e])
      change (act b g (.inr (i,c,d))).left z * (act b g (.inr (j,d⁻¹,c⁻¹))).left
        ((act b g (.inr (i,c,d))).right⁻¹*z) = 1
      have h : (b i)⁻¹*z = (b i)⁻¹ ↔ z = 1 := by rw [inv_mul_eq_iff_eq_mul,mul_inv_cancel]
      have h' : (b i)⁻¹*z = 1 ↔ z = b i := by rw [inv_mul_eq_one,eq_comm]
      simp only [act,e,h,h']
      split_ifs <;> exact Prod.ext (by simp) (by simp [mul_assoc])
  intro p e
  cases p with
  | inl a => exact hg.ne a (by rw [← l1,e]; rfl)
  | inr i => exact hb.ne _ (congrArg RegularWreathProduct.right e)

lemma letter_frame {C : Type} [Lane C] (R : Rules C) : Frame (letter R) :=
  ⟨letter_inj R,fun a => ⟨turn a,letter_flip R a⟩,letter_ne R⟩

end Cheeger.Speed.Route
