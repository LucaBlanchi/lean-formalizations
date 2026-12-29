module

public import Proofs.Fox
public import Proofs.Branch
public import Mathlib.Data.Fin.VecNotation

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers
variable {K H : Type} [Field K] [Group H]

def translate (g : H) (f : H → K) : H → K := fun x => f (x*g)

def differences (W : Submodule K (H → K)) : Subgroup H where
  carrier := {g | ∀ f, f - translate g f ∈ W}
  one_mem' := by intro f; simp [show translate 1 f = f by ext; simp [translate]]
  mul_mem' := by
    intro g h hg hh f
    have e : translate g (translate h f) = translate (g*h) f := by ext; simp [translate,mul_assoc]
    simpa only [e,sub_add_sub_cancel] using W.add_mem (hh f) (hg (translate h f))
  inv_mem' := by
    intro g hg f
    have h := W.neg_mem (hg (translate g⁻¹ f))
    have e : translate g (translate g⁻¹ f) = f := by ext; simp [translate]
    simpa [e] using h

lemma comm_fibre (a b : Lift K H) :
    (comm a b).fibre = a.fibre - translate (a.base*b.base*a.base⁻¹) a.fibre +
      (translate a.base b.fibre - translate (comm a.base b.base) b.fibre) := by
  ext
  simp [comm,translate,mul_assoc]; abel

lemma comm_base (a b : Lift K H) : (comm a b).base = comm a.base b.base := rfl

lemma two_handles (W : Submodule K (H → K)) (a b : H)
    (h : ∀ f g : H → K, (comm (⟨a,f⟩ : Lift K H) ⟨b,g⟩).fibre ∈ W) :
    a ∈ differences W ∧ b ∈ differences W := by
  let D := differences W
  have E : a*b*a⁻¹ ∈ D := by
    intro f
    have he := h f 0
    rw [comm_fibre] at he
    simpa only [show ∀ x : H, translate x (0:H→K) = 0 by intros; rfl,sub_zero,add_zero] using he
  have F : comm a b * a⁻¹ ∈ D := by
    intro g
    have he := h 0 (translate a⁻¹ g)
    rw [comm_fibre] at he
    have E₁ : translate a (translate a⁻¹ g) = g := by ext; simp [translate]
    have E₂ : translate (comm a b) (translate a⁻¹ g) = translate (comm a b*a⁻¹) g := by
      ext; simp [translate,mul_assoc]
    simpa only [show ∀ x : H, translate x (0:H→K) = 0 by intros; rfl,sub_zero,zero_add,E₁,E₂] using he
  have G : a*b ∈ D := by
    convert D.inv_mem (D.mul_mem (D.inv_mem E) F) using 1
    unfold comm; group
  have U : a ∈ D := by
    convert D.mul_mem (D.inv_mem E) G using 1
    group
  exact ⟨U,by simpa using D.mul_mem (D.inv_mem U) G⟩

def pencil (K : Type) [Field K] (ρ : Fin 4 → H) :
    (Fin 4 → H → K) →ₗ[K] (H → K) :=
  (LinearMap.proj ()).comp (jac K ρ (fun _ : Unit => V))

lemma pencil_apply (ρ : Fin 4 → H) (f : Fin 4 → H → K) :
    pencil K ρ f = (comm (⟨ρ 0,f 0⟩ : Lift K H) ⟨ρ 1,f 1⟩).fibre +
      translate (comm (ρ 0) (ρ 1)) (comm (⟨ρ 2,f 2⟩ : Lift K H) ⟨ρ 3,f 3⟩).fibre := by
  change (evaluate ρ f V).fibre = _
  simp only [V,comm,map_mul,map_inv,evaluate_of]; rfl

lemma pairs (ρ : Fin 4 → H) (b : F) :
    FreeGroup.lift ρ b ∈ differences (LinearMap.range (pencil K ρ)) := by
  let W := LinearMap.range (pencil K ρ)
  have h (x y : H) : (comm (⟨x,0⟩ : Lift K H) ⟨y,0⟩).fibre = 0 := by
    ext; simp [comm]
  obtain ⟨h₀,h₁⟩ := two_handles W (ρ 0) (ρ 1) (by
    intro f g
    refine ⟨![f,g,0,0],?_⟩
    rw [pencil_apply]
    change _ + translate _ (comm (⟨ρ 2,0⟩ : Lift K H) ⟨ρ 3,0⟩).fibre = _
    rw [h,show translate (comm (ρ 0) (ρ 1)) (0:H→K) = 0 from rfl,add_zero]; rfl)
  let D := differences W
  have C : comm (ρ 0) (ρ 1) ∈ D :=
    D.mul_mem (D.mul_mem (D.mul_mem h₀ h₁) (D.inv_mem h₀)) (D.inv_mem h₁)
  obtain ⟨h₂,h₃⟩ := two_handles W (ρ 2) (ρ 3) (by
    intro f g
    let x := (comm (⟨ρ 2,f⟩ : Lift K H) ⟨ρ 3,g⟩).fibre
    have he : translate (comm (ρ 0) (ρ 1)) x ∈ W := by
      refine ⟨![0,0,f,g],?_⟩
      rw [pencil_apply]
      change (comm (⟨ρ 0,0⟩ : Lift K H) ⟨ρ 1,0⟩).fibre + _ = _
      rw [h,zero_add]; rfl
    simpa using W.add_mem (C x) he)
  induction b using FreeGroup.induction_on with
  | one => rw [map_one]; exact D.one_mem
  | of b => rw [FreeGroup.lift_apply_of]; fin_cases b <;> assumption
  | inv_of b hb => rw [map_inv]; exact D.inv_mem hb
  | mul a b ha hb => rw [map_mul]; exact D.mul_mem ha hb

end PadicBetti.Power
