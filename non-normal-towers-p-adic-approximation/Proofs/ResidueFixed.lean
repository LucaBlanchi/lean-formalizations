module

public import Proofs.ResidueMove

/-! Reduction modulo q commutes with taking S-invariants for a lattice
if q is coprime to |S|. Injectivity uses torsion freeness. Surjectivity
uses the norm element and Bézout's identity. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {Q V : Type} [Group Q] [AddCommGroup V] [Module ℚ V]
  {ρ : Q →* Module.End ℚ V} {M : Submodule ℤ V} (stable : StableLattice ρ M)
  (S : Subgroup Q) {q : ℕ}

def redInclusion (ρ : Q →* Module.End ℚ V) (S : Subgroup Q) (M : Submodule ℤ V) (q : ℕ) :
    residue (sectionLattice ρ S M) q →+ residue M q :=
  resMap q (sectionInclusion ρ S M).toAddMonoidHom

lemma redInclusion_inj (pos : q ≠ 0) : Function.Injective (redInclusion ρ S M q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := red_onto _ z
  change red q (sectionInclusion ρ S M x) = 0 at hz
  obtain ⟨y,hy⟩ := (red_zero _ _).mp hz
  have he : q • y.val = x.val.val := congrArg Subtype.val hy
  have inv : y.val ∈ linFixed ρ S := by
    intro g hg
    apply smul_right_injective V (show (q:ℚ) ≠ 0 from Nat.cast_ne_zero.mpr pos)
    simp only [Nat.cast_smul_eq_nsmul]
    change q • ρ g y.val = q • y.val
    rw [←map_nsmul,he]
    exact x.val.property g hg
  exact (red_zero _ _).mpr ⟨⟨⟨y.val,inv⟩,y.property⟩, Subtype.ext (Subtype.ext he)⟩

lemma redInclusion_fixed (q : ℕ) (z : residue (sectionLattice ρ S M) q) :
    redInclusion ρ S M q z ∈ fixed (residueMove stable q) S := by
  obtain ⟨x,rfl⟩ := red_onto _ z
  intro g hg
  change red q (integralMove stable g (sectionInclusion ρ S M x)) =
    red q (sectionInclusion ρ S M x)
  exact congrArg (red q) (Subtype.ext (x.val.property g hg))

lemma bezout_lift {A : Type} [AddCommGroup A] {n : ℕ} (co : n.Coprime q)
    (z : residue A q) :
    (n.gcdA q) • (n • z) = z := by
  have h := Nat.gcd_eq_gcd_ab n q
  rw [co.gcd_eq_one,Nat.cast_one] at h
  calc
    _ = ((n:ℤ)*n.gcdA q + (q:ℤ)*n.gcdB q) • z := by
      rw [add_smul,mul_comm (n:ℤ),mul_comm (q:ℤ),mul_smul,mul_smul,
        Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,red_scale,smul_zero,add_zero]
    _ = z := by rw [←h,one_smul]

include stable in
lemma redInclusion_surj [Finite S] (co : (Nat.card S).Coprime q) (z : residue M q)
    (hz : z ∈ fixed (residueMove stable q) S) :
    ∃ x, redInclusion ρ S M q x = z := by
  let := Fintype.ofFinite S
  obtain ⟨x,rfl⟩ := red_onto _ z
  let y := ∑ s : S, integralMove stable s x
  have inv : y.val ∈ linFixed ρ S := by
    intro g hg
    change (integralMove stable g y).val = y.val
    apply congrArg Subtype.val
    unfold y
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨g,hg⟩ : S)) _ _ fun s => (int_mul stable g s x).symm
  have val : red q y = Nat.card S • red q x := by
    unfold y
    rw [map_sum]
    simp only [←move_red,hz _ (Subtype.property _),Finset.sum_const,
      Finset.card_univ,Nat.card_eq_fintype_card]
  let w : sectionLattice ρ S M := ⟨⟨y.val,inv⟩,y.property⟩
  refine ⟨(Nat.card S).gcdA q • red q w,?_⟩
  rw [map_zsmul]
  change (Nat.card S).gcdA q • red q y = red q x
  rw [val,bezout_lift co]

lemma fixed_reduction [Finite S] (pos : q ≠ 0) (co : (Nat.card S).Coprime q) :
    Nat.card (fixed (residueMove stable q) S) =
      Nat.card (residue (sectionLattice ρ S M) q) := by
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective (fun z => (⟨redInclusion ρ S M q z,redInclusion_fixed stable S q z⟩ :
    fixed (residueMove stable q) S))
  constructor
  · intro x y he
    exact redInclusion_inj S pos (congrArg Subtype.val he)
  · rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := redInclusion_surj stable S co z hz
    exact ⟨w,Subtype.ext hw⟩

end NonNormalTower
