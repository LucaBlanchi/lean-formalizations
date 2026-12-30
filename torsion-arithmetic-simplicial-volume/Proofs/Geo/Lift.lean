module

public import Proofs.Geo.Length

/-! Lifting primitives through reduction and the integral connecting class. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

abbrev Mod (p k : ℕ) := ZMod (p^k)

def red (p k : ℕ) (f : X _⦋d⦌ → ℤ) := fun x => (f x : Mod p k)

lemma red_surj (a : X _⦋d⦌ → Mod p k) : ∃ f, red p k f = a := by
  refine ⟨fun x => (a x).val,?_⟩
  ext x
  simp [red]

lemma red_δ (p k : ℕ) (f : X _⦋d⦌ → ℤ) :
    red p k (δ ℤ f) = δ (Mod p k) (red p k f) := by
  funext x
  simp [red,δ]

omit [Fact p.Prime] in lemma red_kernel (a : X _⦋d⦌ → ℤ) (e : red p k a = 0) :
    ∃ b, a = (p:ℤ)^k • b := by
  have t (x : X _⦋d⦌) : (p:ℤ)^k ∣ a x := by
    simpa [red,ZMod.intCast_zmod_eq_zero_iff_dvd] using congrFun e x
  choose b g using t
  exact ⟨b,funext g⟩

lemma exact_lift (a : X _⦋d⦌ → ℤ) (e : red p k a ∈ exacts (Mod p k) X d) :
    ∃ f ∈ exacts ℤ X d, ∃ b, a = f + (p:ℤ)^k • b := by
  obtain ⟨f,w,t⟩ : ∃ f ∈ exacts ℤ X d, red p k f = red p k a := by
    cases d with
    | zero =>
      have q : red p k a = 0 := e
      exact ⟨0,zero_mem _,by rw [q];ext;simp [red]⟩
    | succ d =>
      obtain ⟨u,h⟩ : ∃ u, δ (Mod p k) u = _ := e
      obtain ⟨g,rfl⟩ := red_surj u
      exact ⟨δ ℤ g,⟨g,rfl⟩,(red_δ _ _ _).trans h⟩
  have v : red p k (a-f) = 0 := by
    ext x
    have := congrFun t x
    simp [red] at this ⊢
    rw [this,sub_self]
  obtain ⟨b,h⟩ := red_kernel _ v
  exact ⟨f,w,b,by rw [←h];abel⟩

lemma δ_add (a b : X _⦋d⦌ → R) : δ R (a+b) = δ R a + δ R b := by
  ext;simp [δ,mul_add,sum_add_distrib]

lemma δ_sub (a b : X _⦋d⦌ → R) : δ R (a-b) = δ R a - δ R b := by
  ext;simp [δ,mul_sub,sum_sub_distrib]

lemma δ_smul (t : R) (a : X _⦋d⦌ → R) : δ R (t • a) = t • δ R a := by
  ext
  simp only [δ,Pi.smul_apply,smul_comm _ t,smul_sum]

lemma δ_exact {a : X _⦋d⦌ → R} (e : a ∈ exacts R X d) : δ R a = 0 := by
  cases d with
  | zero =>
    rw [show a = 0 from e]
    ext;simp [δ]
  | succ d =>
    obtain ⟨u,rfl⟩ : ∃ u, δ R u = a := e
    exact funext (δ_closed R u)

lemma δ_cancel (a b : X _⦋d⦌ → ℤ) (e : (p:ℤ)^k • a = (p:ℤ)^k • b) : a = b := by
  funext x
  have := (Fact.out : p.Prime).pos
  exact mul_left_cancel₀ (by positivity : (p:ℤ)^k ≠ 0) (congrFun e x)

end Profile

end CapVolume
