module

public import Proofs.ScaledPresentation

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P B : Type} [Group P] [Group B] {p : P →* B} {t : P →* Torus}
  {φ : B →* MulAut RankFour}

variable {s : Torus →* P} (hs : ∀ z, t (s z) = z) (hp : ∀ z, p (s z) = 1)
  {H : Type} [Group H]

open Machine Monoid

variable [Group.IsFinitelyPresented P] [Group.FG t.ker]

include h hs hp in
omit [Group.IsFinitelyPresented P] [Group.FG t.ker] in
lemma onto_scaled (φ : B →* MulAut RankFour) :
    Function.Surjective (collapse j (act hd r p t φ)) := by
  apply onto h (z:=s (first * second))
  intro a; rw [pure hd (hp _),hs,both hd]

include h hr hs hp in
theorem finite_presentation (φ : B →* MulAut RankFour) :
    Group.IsFinitelyPresented (Ext (act hd r p t φ)) := by
  have := fp_four
  obtain ⟨S,hS,hs'⟩ := Group.fg_iff.mp (generated RankFour)
  obtain ⟨T,hT,ht'⟩ := Group.fg_iff.mp (inferInstance : Group.FG t.ker)
  have := hs'.to_subtype
  have := ht'.to_subtype
  exact Group.IsFinitelyPresented.of_surjective _ (onto_scaled h hd hs hp φ)
    ⟨_,Set.finite_range _,kernel h hd hr hs hp hS hT⟩

include h hr hs hp in
theorem print (ρ : ℕ → B →* MulAut RankFour) (hm : Matrices ρ) :
    Printed (fun i => Ext (act hd r p t (ρ i))) := by
  have := fp_four
  obtain ⟨n,π,hπ,hk⟩ := Group.IsFinitelyPresented.out (G:=Source P)
  obtain ⟨S,hS,hs'⟩ := Group.fg_iff.mp (generated RankFour)
  obtain ⟨T,hT,ht'⟩ := Group.fg_iff.mp (inferInstance : Group.FG t.ker)
  have := hs'.to_subtype
  have := ht'.to_subtype
  refine Machine.lifts hπ hk (fun i => collapse j (act hd r p t (ρ i)))
    (fun i => onto_scaled h hd hs hp _) (fun x : S × (T ⊕ Bool) => fun i => rel s p (ρ i) x)
    ?_ (fun _ => kernel h hd hr hs hp hS hT)
  rintro ⟨x,b⟩
  rcases b with b|b
  · obtain ⟨f,hf,he⟩ := hm (p b.val.val) x.val
    change Spells π (fun i => Coprod.inl (ρ i (p b.val.val) x.val) *
      (MulAut.conj (Coprod.inr b.val.val) (Coprod.inl x.val))⁻¹)
    simp_rw [← he]
    exact (Spells.lattice hπ Coprod.inl hf).mul (Spells.const hπ _)
  · cases b <;> simp only [rel,Sum.map_inr,id_eq,result,label] <;> exact Spells.const hπ _

end ProfiniteFibres.Dilation
