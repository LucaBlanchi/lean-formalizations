module

public import Proofs.Trace.Euler
public import Proofs.BaseMass

/-! From integral vector states to the support trace law and measured Betti numbers. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


open MeasureTheory
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : SSet.{u}} {U : X.Subcomplex} {Γ : Type u} [Group Γ]
  {c : ℕ → ℕ} {L : Dimension (Alg B)} {f : Alg A →⋆ₐ[ℂ] Alg B}

theorem ideal (e : D) : Nonempty
    ((row (fun (_ _ : Fin 1) => e)).range ≃ₗ[D] ↥(D ∙ e)) := by
  let d : Mat D 1 1 := fun _ _ => e
  have hh (x : Fin 1 → D) (i : Fin 1) : row d x i = x 0 * e := by
    change ∑ j : Fin 1, x j * e = _
    simp
  let g : (row d).range →ₗ[D] D := (LinearMap.proj 0).comp (row d).range.subtype
  have he : g.range = D ∙ e := by
    ext x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨_,y,rfl⟩,rfl⟩
      exact ⟨y 0,(hh y 0).symm⟩
    · rintro ⟨r,rfl⟩
      exact ⟨⟨_,fun _ => r,rfl⟩,hh (fun _ => r) 0⟩
  have hi : Function.Injective g := by
    intro x y heq
    apply Subtype.ext
    funext j
    rw [Subsingleton.elim j 0]
    exact heq
  exact ⟨(LinearEquiv.ofInjective g hi).trans (LinearEquiv.ofEq _ _ he)⟩

theorem projection_state (hn : Normalized L η) (e : Alg B) (he : e * e = e) :
    L.size ↥(Alg B ∙ e) = ENNReal.ofReal (⟪η,e.val η⟫_ℂ).re := by
  obtain ⟨i⟩ := ideal e
  rw [← dim_eq L i,hn.2 _ _ (by intro j k; simp [he])]
  simp

def Integrates (P : SimpleFunc Ω ℝ →+* Alg B) (η : K) (μ : Measure Ω) :=
  ∀ x : SimpleFunc Ω ℤ, ENNReal.ofReal (⟪η,(P (Deck.projector x)).val η⟫_ℂ).re =
    μ {z | x z ≠ 0}

theorem trace_law (hn : Normalized L η) {ι : SimpleFunc Ω ℝ →+* Alg B}
    (hi : Integrates ι η μ) : Deck.TraceLaw L μ ι := by
  intro x
  have hp : Deck.projector x * Deck.projector x = Deck.projector x := by
    ext z
    change (if x z = 0 then (0 : ℝ) else 1) * (if x z = 0 then 0 else 1) = _
    simp [Deck.projector]
  rw [projection_state hn _ (by rw [← map_mul,hp])]
  exact hi x

def Cellular (G : Deck U Γ (Alg B)) (a : Diff (Alg A) c)
    (f : Alg A →⋆ₐ[ℂ] Alg B) (m : ℕ) := ∀ d ≤ m,
  Nonempty (Coh (lift f.toRingHom (prior a d)) (lift f.toRingHom (a d)) ≃ₗ[Alg B] G.Coh d)

theorem measured_eq (G : Deck U Γ (Alg B)) {a : Diff (Alg A) c}
    (ha : ComplexUpTo a m) (hn : Normalized L η) (h : Preserves f ξ η)
    (hc : Cellular G a f m) (ε : ℕ) :
    G.betti L m ε = parity a ξ m ε := by
  apply sum_congr rfl
  intro d hd
  have hdm := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)
  obtain ⟨e⟩ := hc d hdm
  rw [← dim_eq L e,cohomology_trace _ _ hn h (ha.2 d hdm)]
  rfl

theorem measured (G : Deck U Γ (Alg B)) (P : G.Crossed μ)
    (b : Chains ℤ X m) {a : Diff (Alg A) c} (ha : ComplexUpTo a m)
    (hn : Normalized L η) (h : Preserves f ξ η) (hi : Integrates P.ι η μ)
    (hc : Cellular G a f m) (hd : G.Dual (Deck.fromInt (Alg B) b)) :
    max (parity a ξ m 0) (parity a ξ m 1) ≤ P.massInf b (Deck.supportCost μ) := by
  rw [← measured_eq G ha hn h hc,← measured_eq G ha hn h hc]
  exact (P.measured b hd L (trace_law hn hi)).1

end CapVolume.Trace
