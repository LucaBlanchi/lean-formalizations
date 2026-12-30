module

public import Proofs.Projection

@[expose] public noncomputable section

namespace Mnev
variable {N K E T : Type}

/-- Continuity uses only the domain on which all denominators are nonzero. -/
lemma Rat.continuous [TopologicalSpace T] {B : Seed T} {g : T → ℝ} (h : Rat B g)
    (source : ∀ f, B f → Continuous f) : Continuous g := by
  induction h with
  | source h => exact source _ h
  | one => exact continuous_const
  | add _ _ u v => exact u.add v
  | sub _ _ u v => exact u.sub v
  | mul _ _ u v => exact u.mul v
  | div _ _ h u v => exact u.div v h

lemma Stable.explicit [Fintype N] {f : K → MvPolynomial N ℤ} {a b c u : E} {r : N → Fin 4 → E}
    {χ : (K → Ordering) → E → E → E → Ordering}
    (h : Stable f a b c u r χ) : StableEquivalence f a b c χ := by
  classical
  obtain ⟨S,p,base,B,hb,parts,hbase,adds,fwd,bwd⟩ := h
  let X (σ : K → Ordering) : Set (N → ℝ) := {x | ∀ k, sgn (value (f k) x) = σ k}
  obtain ⟨I,_,w,eq,proj,keeps⟩ := adds.projections hb X
  subst B
  let Y := strata w (fun σ s => base s ∈ X σ)
  let Z (σ : K → Ordering) := {P | Realizes a b c (χ σ) P}
  let U := ⋃ σ, Y σ
  let V := ⋃ σ, Z σ
  have wu (s) : w s ∈ U :=
    Set.mem_iUnion.mpr ⟨fun k => sgn (value (f k) (base s)),s,rfl,fun _ => rfl⟩
  have pv (s) : p s ∈ V := Set.mem_iUnion.mpr
    ⟨fun k => sgn (value (f k) (base s)),(parts _ _).mpr ⟨s,rfl,fun _ => rfl⟩⟩
  have ontoU (x : U) : ∃ s, w s = x.val := by
    obtain ⟨σ,s,e,_⟩ := Set.mem_iUnion.mp x.property
    exact ⟨s,e⟩
  have ontoV (x : V) : ∃ s, p s = x.val := by
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨s,e,_⟩ := (parts σ x.val).mp hσ
    exact ⟨s,e⟩
  choose L hl using ontoU
  choose R hr using ontoV
  let F (x : U) : V := ⟨p (L x),pv _⟩
  let G (x : V) : U := ⟨w (R x),wu _⟩
  have fg (x : V) : F (G x) = x := by
    have e : agree (family w) (L (G x)) (R x) := by
      rintro _ ⟨i,rfl⟩; exact congrFun (hl (G x)) i
    apply Subtype.ext
    apply Eq.trans _ (hr x)
    funext i
    exact Prod.ext ((fwd _ ⟨i,.inl rfl⟩).equal e) ((fwd _ ⟨i,.inr rfl⟩).equal e)
  have gf (x : U) : G (F x) = x := by
    have e : agree (charts p) (R (F x)) (L x) := by
      rintro _ ⟨i,rfl|rfl⟩
      · exact congrArg Prod.fst (congrFun (hr (F x)) i)
      · exact congrArg Prod.snd (congrFun (hr (F x)) i)
    apply Subtype.ext
    apply Eq.trans _ (hl x)
    funext i
    exact (bwd _ ⟨i,rfl⟩).equal e
  have ratF (g) (hg : charts (fun x => (F x).val) g) :
      Rat (family (Subtype.val : U → _)) g := by
    have src (q) (hq : family w q) : Rat (family (Subtype.val : U → _)) (fun x => q (L x)) := by
      obtain ⟨i,rfl⟩ := hq
      exact .source ⟨i,funext fun x => congrFun (hl x) i⟩
    obtain ⟨i,rfl|rfl⟩ := hg
    · exact (fwd _ ⟨i,.inl rfl⟩).map L src
    exact (fwd _ ⟨i,.inr rfl⟩).map L src
  have ratG (i) : Rat (charts (Subtype.val : V → _)) (fun x => (G x).val i) := by
    apply (bwd _ ⟨i,rfl⟩).map R
    rintro _ ⟨j,rfl|rfl⟩
    · exact .source ⟨j,.inl (funext fun x => congrArg Prod.fst (congrFun (hr x) j))⟩
    exact .source ⟨j,.inr (funext fun x => congrArg Prod.snd (congrFun (hr x) j))⟩
  have cf : Continuous F := by
    have c (g) (hg : family (Subtype.val : U → _) g) : Continuous g := by
      obtain ⟨i,rfl⟩ := hg
      exact (continuous_apply i).comp continuous_subtype_val
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((ratF _ ⟨i,.inl rfl⟩).continuous c).prodMk ((ratF _ ⟨i,.inr rfl⟩).continuous c)
  have cg : Continuous G := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply (ratG i).continuous
    rintro _ ⟨j,rfl|rfl⟩
    · exact ((continuous_apply j).comp continuous_subtype_val).fst
    exact ((continuous_apply j).comp continuous_subtype_val).snd
  let e : U ≃ₜ V := ⟨⟨F,G,gf,fg⟩,cf,cg⟩
  refine ⟨I,inferInstance,Y,proj,e,?_,ratF,ratG⟩
  intro σ x
  change x.val ∈ Y σ ↔ Realizes a b c (χ σ) (p (L x))
  rw [parts]
  constructor
  · rintro ⟨s,hs,hσ⟩
    have eq := keeps (L x) s ((hl x).trans hs.symm)
    exact ⟨L x,rfl,by rw [eq]; exact hσ⟩
  rintro ⟨s,hs,hσ⟩
  have eq : base (L x) = base s := by rw [← hbase,← hbase,hs]
  exact ⟨L x,hl x,by change base (L x) ∈ X σ; rw [eq]; exact hσ⟩

end Mnev
