module

public import Proofs.Reverse
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open MvPolynomial Finset Classical

/-- All functions in this predicate are represented in one common coordinate system. -/
def Poly {Ω : Type 1} {σ : Type} (v : Ω → σ → ℤ) (f : Ω → ℤ) :=
  ∃ p : MvPolynomial σ ℤ, ∀ x, eval (v x) p = f x

namespace Poly
variable {Ω Ψ : Type 1} {σ τ : Type} {v : Ω → σ → ℤ} {w : Ψ → τ → ℤ}
    {f g : Ω → ℤ}

lemma zero (v : Ω → σ → ℤ) : Poly v 0 := ⟨0,fun _ => map_zero _⟩

lemma add (hf : Poly v f) (hg : Poly v g) : Poly v (f+g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]; rfl⟩

lemma sub (hf : Poly v f) (hg : Poly v g) : Poly v (f-g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]; rfl⟩

lemma sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℤ) (h : ∀ i, Poly v (f i)) :
    Poly v (fun x => ∑ i ∈ s, f i x) := by
  choose p hp using h
  exact ⟨∑ i ∈ s, p i,fun x => by rw [map_sum]; exact sum_congr rfl fun i _ => hp i x⟩

lemma products {ι : Type} [Fintype ι] (f : ι → Ω → ℤ) (h : ∀ i, Poly v (f i)) :
    Poly v (fun x => ∏ i, f i x) := by
  choose p hp using h
  exact ⟨∏ i, p i,fun x => by rw [map_prod]; exact prod_congr rfl fun i _ => hp i x⟩

lemma difference {g : Ψ → ℤ} (hf : Poly v f) (hg : Poly w g) :
    Poly (fun z : Ω × Ψ => Sum.elim (v z.1) (w z.2)) (fun z => f z.1 - g z.2) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨rename Sum.inl p - rename Sum.inr q,fun z => ?_⟩
  rw [map_sub,eval_rename,eval_rename]
  exact congrArg₂ (· - ·) (hp z.1) (hq z.2)

lemma bounded [Finite σ] (P : FG → MvPolynomial σ ℤ) :
    ∃ n : ℕ, ∀ x : σ → ℤ,
      (∀ T : FG, Nat.card T ≤ n → eval x (P T) = 0) →
      ∀ T : FG, eval x (P T) = 0 := by
  let S := Set.range P
  let R := MvPolynomial σ ℤ
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) S).mp
    (IsNoetherian.noetherian _)
  let t (i : ↥s) := (hs i.2).choose
  refine ⟨univ.sup (fun i => Nat.card (t i)),fun x hx T => ?_⟩
  apply RingHom.mem_ker.mp
  have le : Ideal.span S ≤ RingHom.ker (eval x) := by
    change Submodule.span R S ≤ _
    rw [e]
    apply Ideal.span_le.mpr
    intro p hp
    let i : ↥s := ⟨p,hp⟩
    have ep : P (t i) = p := (hs i.2).choose_spec
    rw [← ep]
    exact RingHom.mem_ker.mpr (hx _ (le_sup (f := fun i => Nat.card (t i)) (mem_univ i)))
  exact le (Ideal.subset_span (Set.mem_range_self T))

theorem compare [Finite σ] [Finite τ] (f : FG → Ω → ℤ) (g : FG → Ψ → ℤ)
    (hf : ∀ T, Poly v (f T)) (hg : ∀ T, Poly w (g T)) :
    ∃ n : ℕ, ∀ x y, (∀ T : FG, Nat.card T ≤ n → f T x = g T y) →
      ∀ T : FG, f T x = g T y := by
  choose p hp using fun T => difference (hf T) (hg T)
  obtain ⟨n,hn⟩ := bounded p
  refine ⟨n,fun x y h T => sub_eq_zero.mp ?_⟩
  refine (hp T (x,y)).symm.trans (hn _ ?_ T)
  intro U hu
  rw [hp]
  exact sub_eq_zero.mpr (h U hu)

end Poly
end TwoProfiles.Tests
