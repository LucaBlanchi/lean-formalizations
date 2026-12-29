module

public import Proofs.Align

@[expose] public noncomputable section

namespace ProfiniteFibres

open Filter Monoid

variable {ι B R Q A D : Type} [Group B] [Group R] [Group Q] [Group A] [Group D]

/-- Every finite probe of the target pulls back to a fixed homomorphism
on a large set of parameters, simultaneously for all arguments. -/
def Consistent (u : Ultrafilter ι) (M : ι → B → R) :=
  ∀ (F : Type) [Group F] [Finite F] (η : R →* F),
    ∃ φ : B →* F, ∀ᶠ i in (u : Filter ι), ∀ b, η (M i b) = φ b

lemma Consistent.transfer {u : Ultrafilter ι} {M : ι → B → R} (h : Consistent u M)
    (hs : ∀ i, Function.Surjective (M i))
    {F : Type} [Group F] [Finite F] (η : R →* F) (hη : Function.Surjective η) :
    ∃ φ : B →* F, Function.Surjective φ := by
  obtain ⟨φ,hφ⟩ := h F η
  obtain ⟨i,hi⟩ := hφ.exists
  exact ⟨φ,show Function.Surjective φ by rw [← funext hi]; exact hη.comp (hs i)⟩

lemma twist_depends (f : Double B →* D) {r s : B} (h : f (Coprod.inl r) = f (Coprod.inl s))
    (x : Double B) : f (twist r x) = f (twist s x) := by
  induction x using Coprod.induction_on with
  | inl a => simp
  | inr b => simp [h]
  | mul _ _ h₁ h₂ => simp only [map_mul,h₁,h₂]

namespace Input

variable (I : Input B R Q) (ρ : Double R × Double R →* MulAut A)

lemma change_depends {s t : R} (η : I.Extension ρ t →* D) {r v : B}
    (h : η (SemidirectProduct.inr (Coprod.inl r)) = η (SemidirectProduct.inr (Coprod.inl v)))
    (x : I.Extension ρ s) :
    η (I.change ρ s t r x) = η (I.change ρ s t v x) := by
  change η ⟨x.left,twist r x.right⟩ = η ⟨x.left,twist v x.right⟩
  rw [SemidirectProduct.mk_eq_inl_mul_inr,SemidirectProduct.mk_eq_inl_mul_inr,map_mul,map_mul]
  exact congrArg (_ * ·) (twist_depends (η.comp SemidirectProduct.inr) h x.right)

lemma coherent [Group.FG A] {s t : R} {u : Ultrafilter ι} {V : ι → B} (h : I.Aligned s t u V) :
    Consistent u (fun i => (I.change ρ s t (V i) : I.Extension ρ s → I.Extension ρ t)) := by
  intro F _ _ η
  have := finite_probes A F
  have hh := h _ (probeAction ρ F)
  obtain ⟨a,ha⟩ := freeze u (fun i => η (SemidirectProduct.inr (Coprod.inl (V i))))
  obtain ⟨i,hi,h'⟩ := (hh.and ha).exists
  let φ : I.Extension ρ s →* F := {
    toFun := fun x => η (I.change ρ s t (V i) x)
    map_one' := by
      change η ⟨1,twist (V i) 1⟩ = 1
      rw [map_one]; exact map_one η
    map_mul' := I.transport ρ s t η (V i) hi }
  refine ⟨φ,?_⟩
  filter_upwards [ha] with j hj x
  exact I.change_depends ρ η (hj.trans h'.symm) x

end Input
end ProfiniteFibres
