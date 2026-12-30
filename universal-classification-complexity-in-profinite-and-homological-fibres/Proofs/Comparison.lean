module

public import Proofs.StableDual
public import Proofs.ScalarHomology

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open Chains
def over {G D : Type} [Group G] [Group D] (p : G →* D) (V : Subgroup D) :
    V.comap p →* V := (p.comp (V.comap p).subtype).codRestrict V (fun g => g.property)

def Comparison {G D E : Type} [Group G] [Group D] [Group E]
    (p : G →* D) (u : E →* D) (V : Subgroup D) :=
  RealComparison (over p V) ∧ StableChains (over p V) (over u V) ℤ ∧
    ∀ (M : Type) [AddCommGroup M], Stable (over p V) (over u V) M
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

def Ambient {A B D : Type} [CommGroup A] [Group B] [Group D] {α : B →* MulAut A}
    (p : Ext α →* D) (m : ℕ) :=
  Function.Surjective p ∧ ∀ g, p g = 1 ↔ g ∈ fibreMod α m

lemma Ambient.sub {p : Ext α →* D} (hp : Ambient p m) (V : Subgroup D) :
    Level (V.comap p) (over p V) m := by
  constructor
  · intro x
    obtain ⟨g,hg⟩ := hp.1 x.val
    exact ⟨⟨g,show p g ∈ V from hg.symm ▸ x.property⟩,Subtype.ext hg⟩
  intro x; rw [← Subtype.val_inj]; exact hp.2 x.val

lemma Ambient.refines {p : Ext α →* D} {s : Ext α →* E} (hs : Ambient s n)
    (hu : ∀ x, u (s x) = p x) (V : Subgroup D) :
    ∃ r : V.comap p →* (V.comap u), Level _ r n ∧ Refines (over p V) r (over u V) := by
  let r := (s.comp (V.comap p).subtype).codRestrict (V.comap u)
    (fun x => show u (s x) ∈ V from by rw [hu]; exact x.property)
  have he : Function.Surjective r := by
    intro x; obtain ⟨g,hg⟩ := hs.1 x.val
    refine ⟨⟨g,show p g ∈ V from ?_⟩,Subtype.ext hg⟩
    rw [← hu,hg]; exact x.property
  exact ⟨r,⟨he,fun x => by rw [← Subtype.val_inj]; exact hs.2 _⟩,he,
    fun x => Subtype.ext (hu x.val)⟩

theorem cover_comparison [IsMulTorsionFree A] (h : Localized j)
    {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2)
    {p : Ext α →* D} {s : Ext α →* E} (hp : Ambient p m) (hs : Ambient s n)
    (hu : ∀ x, u (s x) = p x) (V : Subgroup D) (hU : Wide (V.comap p) N)
    (hr : Stages A N m n) : Comparison p u V := by
  obtain ⟨r,hr',he⟩ := hs.refines hu V
  have hc := hp.sub V
  have hl (M : Type) [AddCommGroup M] : Stable (over p V) (over u V) M :=
    stability h hw ha hU hr hc hr' he
  have : Module.Injective ℤ (AddCircle (1:ℚ)) := (Module.Baer.of_divisible _).injective
  refine ⟨?_,stable_dual integral_cogen (hl _),hl⟩
  obtain ⟨a,hs,_⟩ := hr.2
  obtain ⟨b,⟨_,k,hk,hNk,hk',_⟩,_⟩ := hs
  have he : (inr w : Ext α)^k ∈ V.comap p := by
    obtain ⟨t,rfl⟩ := hNk; rw [pow_mul]; exact Subgroup.pow_mem _ (hU.2 _) _
  obtain ⟨z,hz,hz'⟩ := hc.scalar hw ha he hk'
  have hb : Bounded.IsometricComparison (over p V) := Bounded.abelian hc.1
    (fun x y => hc.inj (by rw [map_mul,map_mul,mul_comm]))
  have : Module.Injective ℤ ℚ := (Module.Baer.of_divisible _).injective
  have : Module.Injective ℤ ℝ := (Module.Baer.of_divisible _).injective
  have hh (M : Type) [AddCommGroup M] [Module ℚ M] [Module.Injective ℤ M] :
      OrdinaryComparison (over p V) M :=
    rational h _ hc.inj hc.1 z hz (one_lt_pow₀ (show 1 < (2:ℕ) by decide) hk) hz'
  exact ⟨hb,seminorm hb,hh _,hh _,duality (field_cogen _) (hh _),duality (field_cogen _) (hh _)⟩

end ProfiniteFibres.Ordinary
