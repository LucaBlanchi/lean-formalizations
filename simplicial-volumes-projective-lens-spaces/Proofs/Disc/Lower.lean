module

public import Proofs.Disc.Relative

/-! Torsion on the boundary and the resulting relative gap. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma disc_support_le {z : Sc A (Disc r) 5} (h : DiscBasis z) :
    discSupport A r ≤ z.support.card :=
  Nat.sInf_le (show z.support.card ∈ {t : ℕ | ∃ z : Sc A (Disc r) 5,
    RelativeBasis z ∧ z.support.card = t} from ⟨_,DiscBasis.iff.mp h,rfl⟩)

lemma disc_support_bd {z : Sc A (Disc r) 5} (h : DiscBasis z) :
    sv A r 1 ≤ z.support.card * 5 := by
  obtain ⟨y,g,e⟩ := h
  obtain ⟨f,t,u⟩ := push_left A 4 (rim_inj r)
  apply (sv_le g).trans
  calc
    _ = (f (bd z)).support.card := by rw [e,t]
    _ ≤ _ := (u _).trans (card_bd z)

lemma disc_mass_least {q : ℝ} (h : ∀ z : Sc ℤ_[p] (Disc r) 5, DiscBasis z → q ≤ size z) :
    q ≤ discMass ℤ_[p] r := by
  obtain ⟨z,g⟩ := DiscBasis.exists ℤ_[p] r
  exact le_csInf ⟨_,z,DiscBasis.iff.mp g,rfl⟩ fun _ ⟨y,t,e⟩ => (h _ (DiscBasis.iff.mpr t)).trans_eq e

lemma disc_gap_of_upper (p t : ℕ) [Fact p.Prime]
    (h : ∀ a : ℕ, 0 < a → discSupport (ZMod p) (p^a) ≤ t) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ a ≥ N,
      (discSupport (ZMod p) (p^a) : ℝ) + η ≤ discMass ℤ_[p] (p^a) := by
  obtain ⟨b,q⟩ := sv_unbounded p 0 (↑(t*5 : ℕ))
  let u := ((p:ℝ)^b)⁻¹
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hu : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have f : 0 < u := by unfold u;positivity
  refine ⟨u,f,b+1,fun a e => disc_mass_least fun z g => ?_⟩
  let c := discSupport (ZMod p) (p^a)
  have l : c ≤ (coeff PadicInt.toZMod z).support.card :=
    disc_support_le (g.change PadicInt.toZMod)
  have j := disc_support_bd (g.change (PadicInt.toZModPow (b+1)))
  have d : t*5 < sv (ZMod (p^(b+1))) (p^a) 1 := by exact_mod_cast q a e
  have w : c+1 ≤ (coeff (PadicInt.toZModPow (b+1)) z).support.card := by
    have r : c ≤ t := h _ (by omega)
    omega
  apply le_trans _ (reduction_cost z b)
  calc
    _ = (1-u)*(c:ℝ) + u*(↑(c+1:ℕ):ℝ) := by push_cast;ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) f.le)

end CyclicBar.Geo
