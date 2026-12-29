module

public import Proofs.Blocks

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Filter Topology SoficEntropy.System

/-- All copy-layer pairs at one stage, one resolution. The first
component of a candidate name records accessible colours, not the type. -/
structure Stage where
  X : Type
  Y : Type
  B : Type
  W : Type
  E : Type
  P : Type
  V : Type
  A : Type
  [x : Fintype X]
  [y : Fintype Y]
  [w : Fintype W]
  [e : Fintype E]
  [p : Fintype P]
  [v : Fintype V]
  [a : Fintype A]
  S : System X Y B W
  H₂ : Bits Y →ₗ[F] Bits E
  I : Finset Y
  J : Finset W
  T : Finset P
  coef : P → S.V
  visible : V → A
  given : P → Bits I × Bits J
  kernel : LinearMap.ker H₂ = S.Z
  records_ok : S.optimal I J

attribute [instance] Stage.x Stage.y Stage.w Stage.e Stage.p Stage.v Stage.a

namespace Stage

variable (s : Stage)

abbrev Unknowns := s.P → Bits s.Y × Bits s.W
abbrev Name := (s.V → s.A) × s.Unknowns
abbrev Tests := s.P × Rows s.X s.E s.I s.J

def L := s.S.array s.H₂ s.I s.J s.T s.coef
def target := records s.X s.E s.given
def sites := Fintype.card s.V
def freeBits := s.S.rank * s.T.card

def allExact : Finset s.Unknowns := Finset.univ.filter fun u => s.L u = s.target

def enough (names : Finset s.Name) :=
  s.allExact.card ≤ 2 * (s.allExact.filter (fun u => (s.visible,u) ∈ names)).card

def checkCost (D : ℝ) :=
  (s.sites : ℝ) * Fintype.card s.A + (Fintype.card s.Tests : ℝ) * 2 ≤ D * s.sites

def recovers (names : Finset s.Name) (δ : ℝ) :=
  ∃ j k : ℕ, (j:ℝ) + k ≤ δ * s.sites ∧ ∀ z ∈ names,
    mismatch s.visible z.1 ≤ j ∧ mismatch s.target (s.L z.2) ≤ k

lemma low {names : Finset s.Name} (h : s.enough names) :
    2 ^ s.freeBits ≤ 2 * names.card := by
  have he : s.allExact.card = 2 ^ s.freeBits := by
    have := product_count s.records_ok s.kernel s.T s.coef s.given
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    refine (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)).trans this
    intro u; exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [← he]
  apply h.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun u => (s.visible,u))
  · exact fun u hu => (Finset.mem_filter.mp hu).2
  · exact fun u _ v _ h => congrArg Prod.snd h

lemma high {names : Finset s.Name} {D δ : ℝ} (hd : s.checkCost D) (h : s.recovers names δ) :
    compressed s.sites names.card s.freeBits D δ := by
  obtain ⟨j,k,hk,e⟩ := h
  exact ⟨s.V,s.Tests,s.A,s.Unknowns,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,s.L,s.visible,s.target,names,j,k,
    rfl,rfl,array_dim s.records_ok s.kernel s.T s.coef,hd,hk,e⟩

end Stage

/-- Rate at a fixed resolution, from a positive fraction of exact
completions and recovery of true colours and checks on good names. -/
theorem resolution_rate (s : ℕ → Stage) (names : (i : ℕ) → ℕ → Finset (s i).Name)
    (d D : ℝ) (hN : Tendsto (fun i => ((s i).sites : ℝ)) atTop atTop)
    (hr : Tendsto (fun i => ((s i).freeBits : ℝ) / (s i).sites) atTop (𝓝 d))
    (hD : ∀ᶠ i in atTop, (s i).checkCost D)
    (hl : ∀ m, ∀ᶠ i in atTop, (s i).enough (names i m))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ m, ∀ᶠ i in atTop, (s i).recovers (names i m) δ) :
    lower (fun i => (s i).sites) (fun m i => (names i m).card) = ↑(d * Real.log 2) ∧
    upper (fun i => (s i).sites) (fun m i => (names i m).card) = ↑(d * Real.log 2) := by
  apply squeeze _ (fun i => (s i).freeBits) _ d D hN hr
  · exact fun m => (hl m).mono fun i hi => (s i).low hi
  intro δ hδ
  obtain ⟨m,hm⟩ := hu δ hδ
  exact ⟨m,(hD.and hm).mono fun i hi => (s i).high hi.1 hi.2⟩

end SoficEntropy
