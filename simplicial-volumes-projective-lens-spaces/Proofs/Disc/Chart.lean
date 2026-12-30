module

public import Proofs.Disc.LiftChart

/-! A homeomorphism with the product of a closed hemisphere and a disc. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

abbrev Sheet (r : ℕ) [NeZero r] (j : Bool) := {x : Disc r // foot r x ∈ hemi j}

variable {d : Disc r} {j' : Bool}

lemma radial_rep (h : foot r d ∈ hemi j') : ∃ t : I, ∃ x, d = radial r (t,x) := by
  induction d using Quotient.inductionOn with
  | _ y =>
    rcases y with ⟨t,z⟩|u
    · exact ⟨t,z,rfl⟩
    obtain ⟨z,g,_⟩ := winding_surj r u (show u ∈ hemi j' from h) 1 norm_one
    exact ⟨0,z,by rw [radial_zero,g];rfl⟩

lemma foot_radial (t : I) (x : Odd r 1) : foot r (radial r (t,x)) = projectBase r x := rfl
lemma fibre_radial (j : Bool) (t : I) (x : Odd r 1) :
    fibreD r j (radial r (t,x)) = (t.val:ℂ) * winding r j x := rfl

lemma fibre_norm {t : I} {x : Odd r 1} (h : projectBase r x ∈ hemi j') :
    ‖fibreD r j' (radial r (t,x))‖ = t.val := by
  obtain ⟨y,rfl⟩ := πL_surj _ x
  rw [fibre_radial,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  change _ * ‖unitZ j' y ^ r‖ = _
  rw [norm_pow,unitZ_norm h,one_pow,mul_one]

lemma fibre_le (h : foot r d ∈ hemi j') : ‖fibreD r j' d‖ ≤ 1 := by
  obtain ⟨t,x,rfl⟩ := radial_rep h
  exact (fibre_norm h).le.trans t.property.2

lemma rim_iff_norm (h : foot r d ∈ hemi j') :
    d ∈ Set.range (rim r) ↔ ‖fibreD r j' d‖ = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact fibre_norm (t:=1) (x:=x) h
  obtain ⟨t,x,rfl⟩ := radial_rep h
  intro e
  have v : t = 1 := Subtype.ext ((fibre_norm h).symm.trans e)
  exact ⟨x,by rw [v];rfl⟩

def coordD (r : ℕ) [NeZero r] (j : Bool) : Sheet r j → hemi j × Fibre :=
  fun x => (⟨foot r x.val,x.property⟩,⟨fibreD r j x.val,fibre_le x.property⟩)

lemma coordD_inj (r : ℕ) [NeZero r] (j : Bool) : Function.Injective (coordD r j) := by
  rintro ⟨d,h⟩ ⟨e,g⟩ q
  obtain ⟨t,x,rfl⟩ := radial_rep h
  obtain ⟨u,y,rfl⟩ := radial_rep g
  have v : projectBase r x = projectBase r y := congrArg Subtype.val (congrArg Prod.fst q)
  have f : fibreD r j (radial r (t,x)) = fibreD r j (radial r (u,y)) :=
    congrArg Subtype.val (congrArg Prod.snd q)
  have w : t = u := Subtype.ext ((fibre_norm h).symm.trans
    ((congrArg norm f).trans (fibre_norm g)))
  subst u
  apply Subtype.ext
  by_cases z : t = 0
  · subst t
    change radial r (0,x) = radial r (0,y)
    rw [radial_zero,radial_zero,v]
  have k : (t.val:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun e => z (Subtype.ext e))
  rw [fibre_radial,fibre_radial] at f
  have l := winding_inj (x:=x) h v (mul_left_cancel₀ k f)
  subst y
  rfl

lemma coordD_surj (r : ℕ) [NeZero r] (j : Bool) : Function.Surjective (coordD r j) := by
  rintro ⟨⟨y,e⟩,⟨w,h⟩⟩
  by_cases z : w = 0
  · subst w
    exact ⟨⟨axis r y,e⟩,rfl⟩
  have u : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr z
  have q : ‖w / (‖w‖:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self u]
  obtain ⟨x,f,g⟩ := winding_surj r y e _ q
  let t : I := ⟨‖w‖,norm_nonneg _,h⟩
  refine ⟨⟨radial r (t,x),by rw [foot_radial,f];exact e⟩,Prod.ext (Subtype.ext f) (Subtype.ext ?_)⟩
  change fibreD r j (radial r (t,x)) = w
  rw [fibre_radial,g]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr u)

def chartD (r : ℕ) [NeZero r] (j : Bool) : Sheet r j ≃ₜ hemi j × Fibre := by
  let := disc_compact r
  let : CompactSpace (Sheet r j) := isCompact_iff_compactSpace.mp
    (((hemi_closed j).preimage (foot r).continuous).isCompact)
  refine Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective (coordD r j)
    ⟨coordD_inj _ _,coordD_surj _ _⟩) ?_
  change Continuous (coordD r j)
  exact (((foot r).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
    (((fibreD r j).continuous.comp continuous_subtype_val).subtype_mk _)

end CyclicBar.Geo
