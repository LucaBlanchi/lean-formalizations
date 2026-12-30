module

public import Proofs.Inflation

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D]
variable {I : Type}

def Cochain (U : Subgroup G) (f : C G) :=
  Good f ∧ Invariant U f ∧ f [] = 0

def Cone (U : Subgroup G) (V : I → Subgroup G) (f : C G) (b : I → C G) :=
  Cochain U f ∧ (∀ i, Cochain (V i) (b i)) ∧ ∀ n, ∃ c, ∀ i, HasBound (b i) n c

def Closed (U : Subgroup G) (V : I → Subgroup G) (f : C G) (b : I → C G) :=
  Cone U V f b ∧ diff f = 0 ∧ ∀ i, diff (b i) = f

def Exact (U : Subgroup G) (V : I → Subgroup G) (f : C G) (b : I → C G) :=
  ∃ g a, Cone U V g a ∧ diff g = f ∧ ∀ i, g - diff (a i) = b i

def Relative (p : G →* D) :=
  ∀ (T : Type) (U : Subgroup D) (V : T → Subgroup D), (∀ i, V i ≤ U) →
    let W := U.comap p
    let Z := fun i => (V i).comap p
    (∀ f b, Closed W Z (pull p f) (fun i => pull p (b i)) ↔ Closed U V f b) ∧
    (∀ f b, Exact W Z (pull p f) (fun i => pull p (b i)) ↔ Exact U V f b) ∧
    (∀ f b, Closed W Z f b →
      ∃ g a, Closed U V g a ∧ Exact W Z (pull p g - f) (fun i => pull p (a i) - b i) ∧
        (∀ n c, HasBound f n c → HasBound g n c) ∧
        ∀ n c i, HasBound (b i) n c → HasBound (a i) n c)

variable {p : G →* D} (h : IsometricComparison p)

include h

lemma pull_inj : Function.Injective (pull p) := by
  obtain ⟨s,hs⟩ := h.1.hasRightInverse
  intro f g he
  have e := congrArg (pull s) he
  simpa only [pull_comp,hs.comp_eq_id,pull_id] using e

lemma pull_cochain (U : Subgroup D) (f : C D) :
    Cochain (U.comap p) (pull p f) ↔ Cochain U f := by
  obtain ⟨_,_,_,_,_,hb,hi,_⟩ := h
  simp only [Cochain,Good,hi,hb]
  rfl

lemma pull_cone (U : Subgroup D) (V : I → Subgroup D) (f : C D) (b : I → C D) :
    Cone (U.comap p) (fun i => (V i).comap p) (pull p f) (fun i => pull p (b i)) ↔
      Cone U V f b := by
  have hb := h.2.2.2.2.2.1
  simp only [Cone,pull_cochain h,hb]

lemma pull_closed (U : Subgroup D) (V : I → Subgroup D) (f : C D) (b : I → C D) :
    Closed (U.comap p) (fun i => (V i).comap p) (pull p f) (fun i => pull p (b i)) ↔
      Closed U V f b := by
  simp only [Closed,pull_cone h,← pull_diff,(pull_inj h).eq_iff]
  rw [← (show pull p 0 = 0 from rfl),(pull_inj h).eq_iff]

end ProfiniteFibres.Bounded
