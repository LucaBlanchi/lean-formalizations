module

public import Proofs.Double
public import Proofs.Equations

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
namespace Chains
abbrev C (G R : Type) [CommRing R] := List G →₀ R

def norm {G : Type} [Group G] : List G → List G
  | [] => []
  | a::l => (a::l).map (a⁻¹ * ·)

def simplex {G : Type} [Group G] (R : Type) [CommRing R] (n : ℕ) : Raw G (C G R) :=
  crop (n+1) (fun l => Finsupp.single (norm l) 1)

def proj {G : Type} [Group G] (R : Type) [CommRing R] (n : ℕ) : C G R →ₗ[R] C G R :=
  Finsupp.linearCombination R (simplex R n)

def bd {G : Type} [Group G] (R : Type) [CommRing R] : ℕ → C G R →ₗ[R] C G R
  | 0 => 0
  | n+1 => Finsupp.linearCombination R (dx (simplex R n))

def push {G D : Type} [Group G] [Group D] (R : Type) [CommRing R] (p : G →* D) :
    C G R →ₗ[R] C D R := Finsupp.linearCombination R (fun l => Finsupp.single (l.map p) 1)

def Closed {G R : Type} [Group G] [CommRing R] (n : ℕ) (z : C G R) :=
  proj R n z = z ∧ bd R n z = 0

def HomologyComparison {G D : Type} [Group G] [Group D] (p : G →* D)
    (R : Type) [CommRing R] :=
  ∀ n : ℕ, (∀ z : C G R, Closed n z → Closed n (push R p z)) ∧
    (∀ y : C G R, push R p (bd R (n+1) y) = bd R (n+1) (push R p y)) ∧
    (∀ z : C G R, Closed n z → (∃ y, bd R (n+1) y = push R p z) → ∃ y, bd R (n+1) y = z) ∧
    (∀ w : C D R, Closed n w → ∃ z y, Closed n z ∧ bd R (n+1) y = w - push R p z)
variable {G D R M : Type} [Group G] [Group D] [CommRing R] [AddCommGroup M] [Module R M]
  {n : ℕ} {p : G →* D}
open Finsupp

lemma simplex_pure (R : Type) [CommRing R] (n : ℕ) :
    Pure (n+1) (simplex (G:=G) R n) := pure_crop _ _
lemma simplex_inv (R : Type) [CommRing R] (n : ℕ) :
    Invariant (simplex (G:=G) R n) := by
  intro a; funext l
  simp only [pre,simplex,crop,List.length_map]
  have e : norm (l.map (a * ·)) = norm l := by
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [norm,List.map_cons,List.map_map,inv_mul_cancel]
      rw [show ((a*b)⁻¹ * ·) ∘ (a * ·) = (b⁻¹ * ·) from funext fun _ => by simp [mul_assoc]]
  rw [e]

lemma on_simplex (R : Type) [CommRing R] [Module R M]
    {f : Raw G M} (hf : Pure (n+1) f) (hi : Invariant f) :
    post (linearCombination R f).toAddMonoidHom (simplex R n) = f := by
  funext l
  rw [post_app,simplex,crop]
  by_cases he : l.length = n+1
  · rw [ite_eq_left he,LinearMap.toAddMonoidHom_coe,linearCombination_single,one_smul]
    cases l with
    | nil => rfl
    | cons a l => exact congrFun (hi a⁻¹) (a::l)
  rw [ite_eq_right he,map_zero,hf _ he]

end Chains
end ProfiniteFibres.Ordinary
