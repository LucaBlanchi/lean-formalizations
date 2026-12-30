module

public import Proofs.Geo.Length
public import Proofs.Geo.SpectralBlock

/-! Integral test cochains and relative p-adic cup pairings. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

def relMass {K : Type*} [CommRing K] [Norm K] (A : X.Subcomplex) (c : Chains K X m) :=
  ∑ x ∈ relativeSupport A c, ‖c x‖

def classVolume {K : Type*} [CommRing K] [Norm K] (A : X.Subcomplex)
    (α : homology K A m) :=
  sInf (Set.ofPred fun r : ℝ => ∃ c : Chains K X m, RelativeCycle A c ∧
    (relations K A m).mkQ c = α.val ∧ relMass A c = r)

abbrev Test (p : ℕ) [Fact p.Prime] (X : SSet.{u}) (d : ℕ) :=
  {a : cocycles ℚ_[p] X d // ∀ x, ‖a.val x‖ ≤ 1}

abbrev RelTest (p : ℕ) [Fact p.Prime] (A : X.Subcomplex) (q : ℕ) :=
  {b : Test p X q // ∀ x ∈ A.obj _, b.val.val x = 0}

def pairing (c : Chains ℚ_[p] X m) (a : Test p X d) (b : RelTest p A q) :=
  ∑ j : c.support, c j * a.val.val (front d j.val) * b.val.val.val (back q j.val)

def readRel (b : RelTest p A q) : ModBoundaries ℚ_[p] A q →ₗ[ℚ_[p]] ℚ_[p] :=
  (relations ℚ_[p] A q).liftQ (Finsupp.linearCombination ℚ_[p] b.val.val.val) (by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x,hx,rfl⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,Finsupp.linearCombination_single,one_smul]
      exact b.property x hx
    rintro _ ⟨x,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    simp only [boundary,map_sum,map_smul,Finsupp.linearCombination_single,one_smul]
    exact b.val.val.property x)

lemma read_class (b : RelTest p A q) (x : X _⦋q⦌) :
    readRel b (classOf ℚ_[p] A x) = b.val.val.val x := by
  simp [readRel,classOf]

lemma pair_eq (c : Chains ℚ_[p] X m) (a : Test p X d) (b : RelTest p A q) :
    pairing c a b = readRel b (readBack A c q (word c d a.val)) := by
  simp [readBack,word,map_sum,map_smul,read_class,pairing]

lemma pair_vanish (c : Chains ℚ_[p] X m) (hc : RelativeCycle A c)
    (hd : d < e) (he : e ≤ m) (hp : d%2 = e%2) (a : Test p X d)
    (b : RelTest p A (m-e)) : pairing c a b = 0 := by
  rw [pair_eq,lower_zero A c hc d e hd he hp,map_zero]

lemma pair_rep (α : homology ℚ_[p] A m) (c : Chains ℚ_[p] X m)
    (h : (relations ℚ_[p] A m).mkQ c = α.val) (hd : d ≤ m) (a : Test p X d)
    (b : RelTest p A (m-d)) : pairing c a b = pairing (representative A α) a b := by
  rw [pair_eq,pair_eq]
  exact congrArg (readRel b) (DFunLike.congr_fun
    (cap_congr A _ _ (h.trans (represents A α).2.symm) d hd) a.val)

def trunc (A : X.Subcomplex) (c : Chains R X m) (x : c.support) : R :=
  if x.val ∈ A.obj _ then 0 else c x.val

lemma trunc_mass {K : Type*} [NormedCommRing K]
    (A : X.Subcomplex) (c : Chains K X m) :
    ∑ x, ‖trunc A c x‖ = relMass A c := by
  rw [relMass,relativeSupport,sum_filter,sum_subtype c.support (p:=(· ∈ c.support))
    (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  by_cases t : i.val ∈ A.obj _ <;> simp [trunc,t]

lemma pair_all (c : Chains ℚ_[p] X m) (a : Test p X d) (b : RelTest p A q) :
    ∑ x : c.support, a.val.val (front d x.val) * (trunc A c x * b.val.val.val (back q x.val)) =
    pairing c a b := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x.val ∈ A.obj _
  · have t : back q x.val ∈ A.obj _ := A.map (segment q m (m-q)).op h
    simp [b.property _ t]
  simp only [trunc,ite_eq_right h]
  ring

end Spectrum

end CapVolume
