module

public import Proofs.Handlebody

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open Filter Monoid CategoryTheory

variable {ι B R Q A G : Type} [Group B] [Group R] [Group Q] [Group A] [Group G]
  (I : Input B R Q) (ρ : Double R × Double R →* MulAut A) (p : G →* Double B)

abbrev Via (s : R) := SemidirectProduct A G ((I.action ρ s).comp p)

lemma same (hp : Lifts p) {s t : R} (h : I.π s = I.π t) :
    Nonempty (Via I ρ p s ≃* Via I ρ p t) := by
  obtain ⟨v,hv⟩ := I.equal_match h
  obtain ⟨b,hb⟩ := hp v
  refine ⟨SemidirectProduct.congr (MulEquiv.refl _) b ?_⟩
  intro g
  simp only [Input.action,MonoidHom.comp_apply,hb,hv]
  rfl

def change (s t : R) (b : G ≃* G) (x : Via I ρ p s) : Via I ρ p t := ⟨x.left,b x.right⟩

lemma consistent [Group.FG A] [Group.FG G] {s t : R} {u : Ultrafilter ι} {V : ι → B}
    (h : I.Aligned s t u V) (b : ι → G ≃* G) (hb : ∀ i g, p (b i g) = twist (V i) (p g)) :
    Consistent u (fun i => change I ρ p s t (b i)) := by
  intro F _ _ η
  have := finite_probes A F
  have := finite_probes G F
  have hh := h _ (probeAction ρ F)
  let f (i) := (η.comp SemidirectProduct.inr).comp (b i).toMonoidHom
  obtain ⟨a,ha⟩ := freeze u f
  obtain ⟨i,hi,h'⟩ := (hh.and ha).exists
  let φ : Via I ρ p s →* F := {
    toFun := fun x => η (change I ρ p s t (b i) x)
    map_one' := by
      change η ⟨1,b i 1⟩ = 1
      rw [map_one]; exact map_one η
    map_mul' := by
      intro x y
      have he := action_match ρ (hi (p x.right)) (η.comp SemidirectProduct.inl) y.left
      rw [← map_mul]
      change η ⟨x.left * ρ (I.pair s (p x.right)) y.left,b i (x.right*y.right)⟩ =
        η ⟨x.left * ρ (I.pair t (p (b i x.right))) y.left,b i x.right * b i y.right⟩
      rw [hb,map_mul,SemidirectProduct.mk_eq_inl_mul_inr,SemidirectProduct.mk_eq_inl_mul_inr]
      simp only [MonoidHom.comp_apply] at he
      simp only [map_mul,he] }
  refine ⟨φ,?_⟩
  filter_upwards [ha] with j hj x
  change η ⟨x.left,b j x.right⟩ = η ⟨x.left,b i x.right⟩
  rw [SemidirectProduct.mk_eq_inl_mul_inr,SemidirectProduct.mk_eq_inl_mul_inr,map_mul,map_mul]
  exact congrArg (_ * ·) (DFunLike.congr_fun (hj.trans h'.symm) x.right)

theorem one_genus [Group.FG A] [Group.FG G] (hp : Lifts p) (s t : R) :
    Nonempty (Hat (Via I ρ p s) ≅ Hat (Via I ρ p t)) := by
  obtain ⟨u,V,h⟩ := I.align s t
  choose b hb using fun i => hp (V i)
  apply (consistent I ρ p h b hb).completion_iso
    (consistent I ρ p (I.aligned_symm h) (fun i => (b i).symm) (fun i => lift_inverse (hb i)))
  · intro i x; simp [change]
  · intro i x; simp [change]

end ProfiniteFibres.Surface
