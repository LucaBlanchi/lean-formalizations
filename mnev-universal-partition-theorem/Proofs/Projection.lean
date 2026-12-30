module

public import Proofs.Nash

@[expose] public noncomputable section

namespace Mnev
variable {N K S I E : Type}

/-- Simultaneous stable projections. At each step the old coordinates
are retained and the new scalar satisfies exactly the displayed system
of strict affine inequalities with integer polynomial coefficients.
The projection must map each new stratum onto its predecessor. -/
inductive Projections (X : K → Set (N → ℝ)) : {I : Type} → (K → Set (I → ℝ)) → Prop
  | start : Projections X X
  | step {I J : Type} [Finite J] {Y : K → Set (I → ℝ)}
      (h : Projections X Y) (a b : J → (I → ℝ) → ℝ)
      (pa : ∀ j, Poly (family id) (a j)) (pb : ∀ j, Poly (family id) (b j))
      (onto : ∀ k, ∀ x ∈ Y k, ∃ t, ∀ j, 0 < a j x + b j x * t) :
      Projections X (I := Option I) (fun k z =>
        (fun i => z (some i)) ∈ Y k ∧
        ∀ j, 0 < a j (fun i => z (some i)) + b j (fun i => z (some i)) * z none)

/-- A rational homeomorphism of the two unions after a common sequence
of stable projections. All individual strata correspond under it. -/
def StableEquivalence (f : K → MvPolynomial N ℤ) (a b c : E)
    (χ : (K → Ordering) → E → E → E → Ordering) :=
  ∃ (I : Type) (_ : Fintype I) (Y : (K → Ordering) → Set (I → ℝ)),
    Projections (fun σ x => ∀ k, sgn (value (f k) x) = σ k) Y ∧
    ∃ e : (⋃ σ, Y σ) ≃ₜ (⋃ σ, {p | Realizes a b c (χ σ) p}),
      (∀ σ x, x.val ∈ Y σ ↔ Realizes a b c (χ σ) (e x).val) ∧
      (∀ g, charts (fun x => (e x).val) g → Rat (family Subtype.val) g) ∧
      ∀ i, Rat (charts Subtype.val) (fun p => (e.symm p).val i)

variable {B C : Seed S}

lemma Rat.polynomials {w : S → I → ℝ} {g : S → ℝ} (h : Rat (family w) g) :
    ∃ n d, Poly (family (id : (I → ℝ) → _)) n ∧ Poly (family id) d ∧
      ∀ s, 0 < d (w s) ∧ n (w s) = g s * d (w s) := by
  apply h.positiveFraction w
  rintro _ ⟨i,rfl⟩
  exact ⟨fun x => x i,.source ⟨i,rfl⟩,fun _ => rfl⟩

lemma IntervalStep.clear {w : S → I → ℝ} {z : S → ℝ} (h : IntervalStep (family w) z) :
    ∃ J : Type, Finite J ∧ ∃ a b : J → (I → ℝ) → ℝ, (∀ j, Poly (family id) (a j)) ∧
      (∀ j, Poly (family id) (b j)) ∧
      ∀ s t, (∃ u, w u = w s ∧ z u = t) ↔ ∀ j, 0 < a j (w s) + b j (w s) * t := by
  obtain ⟨J,f,α,β,ha,hb,cuts⟩ := h
  choose n d hn hd u using fun j => (ha j).polynomials
  choose m e hm he v using fun j => (hb j).polynomials
  refine ⟨J,f,_,_,fun j => (hn j).mul (he j),fun j => (hm j).mul (hd j),fun s t => ?_⟩
  have eq (r : S) : w r = w s ↔ agree (family w) s r := by
    constructor
    · rintro l _ ⟨i,rfl⟩
      exact (congrFun l i).symm
    exact fun h => funext (fun i => (h _ ⟨i,rfl⟩).symm)
  simp only [eq,cuts]
  apply forall_congr'
  intro j
  rw [(u j s).2,(v j s).2]
  convert (mul_pos_iff_of_pos_right (mul_pos (u j s).1 (v j s).1) (a := α j s + β j s * t)).symm using 2
  ring

def strata (w : S → I → ℝ) (P : K → S → Prop) (k : K) : Set (I → ℝ) :=
  {x | ∃ s, w s = x ∧ P k s}

lemma Adds.projections [Fintype N] {base : S → N → ℝ}
    (h : Adds (family base) B) (onto : Function.Surjective base) (X : K → Set (N → ℝ)) :
    ∃ (I : Type) (_ : Fintype I) (w : S → I → ℝ), B = family w ∧
      Projections X (strata w (fun k s => base s ∈ X k)) ∧ ∀ s t, w s = w t → base s = base t := by
  induction h with
  | refl =>
    refine ⟨N,inferInstance,base,rfl,?_,fun _ _ h => h⟩
    have e : strata base (fun k s => base s ∈ X k) = X := by
      ext k x
      constructor
      · rintro ⟨s,rfl,h⟩; exact h
      intro hx
      obtain ⟨s,rfl⟩ := onto x
      exact ⟨s,rfl,hx⟩
    rw [e]; exact .start
  | @step C z _ step ih =>
    obtain ⟨I,_,w,rfl',prev,keeps⟩ := ih
    subst C
    obtain ⟨J,inst,a,b,pa,pb,test⟩ := step.clear
    let W (s : S) (i : Option I) := Option.elim i (z s) (w s)
    have restore {s t : S} (e : W s = W t) : w s = w t :=
      funext fun i => congrFun e (some i)
    refine ⟨Option I,inferInstance,W,?_,?_,fun s t e => keeps s t (restore e)⟩
    · ext g
      constructor
      · rintro (⟨i,rfl⟩|rfl)
        · exact ⟨some i,rfl⟩
        exact ⟨none,rfl⟩
      rintro ⟨(_|i),rfl⟩
      · exact .inr rfl
      exact .inl ⟨i,rfl⟩
    have proj := prev.step a b pa pb (by
      rintro k _ ⟨s,rfl,_⟩
      exact ⟨z s,(test s _).mp ⟨s,rfl,rfl⟩⟩)
    refine Eq.mpr (congrArg (fun Y => Projections X (I := Option I) Y) ?_) proj
    ext k y
    constructor
    · rintro ⟨s,rfl,hs⟩
      exact ⟨⟨s,rfl,hs⟩,(test s _).mp ⟨s,rfl,rfl⟩⟩
    rintro ⟨⟨s,hs,hk⟩,h⟩
    change w s = fun i => y (some i) at hs
    rw [← hs] at h
    obtain ⟨u,hu,zu⟩ := (test s _).mpr h
    refine ⟨u,?_,by simpa only [keeps u s hu] using hk⟩
    funext j
    cases j with
    | none => exact zu
    | some i => exact congrFun (hu.trans hs) i

end Mnev
