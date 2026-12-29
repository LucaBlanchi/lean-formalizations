module

public import Proofs.CrossCycle

@[expose] public section

open scoped Simplicial ENNReal
open Finset MeasureTheory
namespace CapVolume

noncomputable section

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {D : Type u} [Ring D]
  {Γ : Type u} [Group Γ] {Ω : Type u} [MeasurableSpace Ω]
  {m n d q : ℕ}

namespace Deck
variable (G : Deck A Γ D)

def realCoeff (f : SimpleFunc Ω ℤ) := f.map (fun k : ℤ => (k : ℝ))

def projector (f : SimpleFunc Ω ℤ) :=
  f.map (fun k : ℤ => if k = 0 then (0 : ℝ) else 1)

/-- The only trace normalization needed on the function algebra.
The map need not be injective, so passing through a.e. classes is allowed. -/
def TraceLaw (L : Dimension D) (μ : Measure Ω) (ι : SimpleFunc Ω ℝ →+* D) :=
  ∀ f : SimpleFunc Ω ℤ, L.size ↥(D ∙ ι (projector f)) = μ {x | f x ≠ 0}

def supportCost (μ : Measure Ω) (f : SimpleFunc Ω ℤ) := μ {x | f x ≠ 0}
def integralCost (μ : Measure Ω) (f : SimpleFunc Ω ℤ) :=
  ∫⁻ x, ((f x).natAbs : ℝ≥0∞) ∂μ

/-- We allow several lifts in a common orbit. Chain classes are tested
after mapping into D with the conjugation action. This relaxation suffices
for lower bounds, since each genuine representative is admitted. -/
def costInf (b : Ch D X m) (ι : SimpleFunc Ω ℝ →+* D) (cost : SimpleFunc Ω ℤ → ℝ≥0∞) :=
  sInf {r | ∃ c : Ch D X m, G.isCycle c ∧ G.homologous c b ∧
    ∃ f : c.support → SimpleFunc Ω ℤ, (∀ j : c.support, c j = ι (realCoeff (f j))) ∧
      ∑ j : c.support, cost (f j) = r}

/-- Coboundaries of equivariant cochains in the lifted complex. -/
def exacts : (d : ℕ) → Submodule D (X _⦋d⦌ → D) := fun d => match d with
  | 0 => ⊥
  | d+1 => {
      carrier := {a | ∃ b : X _⦋d⦌ → D,
        (∀ g x, b (G.act g x) = b x * (G.ρ g⁻¹).val) ∧ δ ℤ b = a}
      zero_mem' := by
        refine ⟨0, ?_, ?_⟩
        · intros; simp
        · funext x; simp [δ]
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        refine ⟨a+b, ?_, ?_⟩
        · intro g x; simp only [Pi.add_apply, ha, hb, add_mul]
        · funext x; simp only [δ, Pi.add_apply, smul_add, sum_add_distrib]
      smul_mem' := by
        rintro r _ ⟨a,ha,rfl⟩
        refine ⟨r • a, ?_, ?_⟩
        · intro g x; simp only [Pi.smul_apply, ha, smul_eq_mul, mul_assoc]
        · funext x; simp only [δ, Pi.smul_apply, smul_comm _ r, smul_sum]
    }

def cob (d : ℕ) := (G.exacts d).comap (G.coc d).subtype

abbrev Coh (d : ℕ) := G.coc d ⧸ G.cob d

def Dual (b : Ch D X m) := ∀ d ≤ m, ∀ a : G.coc d,
  G.cap b d a = 0 → a ∈ G.cob d

def betti (L : Dimension D) (m ε : ℕ) := ∑ d ∈ degrees m ε, L.size (G.Coh d)

end Deck

end
end CapVolume
