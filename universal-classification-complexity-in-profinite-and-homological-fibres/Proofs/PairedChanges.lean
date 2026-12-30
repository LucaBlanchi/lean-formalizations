module

public import Proofs.ScaledAction

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Filter CategoryTheory

variable {ι W A : Type} [Group W] [CommGroup A]
    (α β : W →* MulAut A) (u : Ultrafilter ι) (b : ι → W ≃* W)

def Agrees :=
  ∀ (F : Type) [Group F] [Finite F] (η : A →* F),
    ∀ᶠ i in (u : Filter ι), ∀ g a, η (β (b i g) a) = η (α g a)

def change (c : W ≃* W) (x : Ext α) : Ext β := ⟨x.left,c x.right⟩

lemma consistent [Group.FG W] (h : Agrees α β u b) :
    Consistent u (fun i => change α β (b i)) := by
  intro F _ _ η
  have := finite_probes W F
  have hh := h _ (η.comp SemidirectProduct.inl)
  let f (i) := (η.comp SemidirectProduct.inr).comp (b i).toMonoidHom
  obtain ⟨a,ha⟩ := freeze u f
  obtain ⟨i,hi,h'⟩ := (hh.and ha).exists
  let φ : Ext α →* F := {
    toFun := fun x => η (change α β (b i) x)
    map_one' := by
      change η ⟨1,b i 1⟩ = 1
      rw [map_one]; exact map_one η
    map_mul' := by
      intro x y
      have he := hi x.right y.left
      rw [← map_mul]
      change η ⟨x.left * α x.right y.left,b i (x.right*y.right)⟩ =
        η ⟨x.left * β (b i x.right) y.left,b i x.right * b i y.right⟩
      rw [map_mul,SemidirectProduct.mk_eq_inl_mul_inr,SemidirectProduct.mk_eq_inl_mul_inr]
      simp only [MonoidHom.comp_apply] at he
      simp only [map_mul,he] }
  refine ⟨φ,?_⟩
  filter_upwards [ha] with j hj x
  change η ⟨x.left,b j x.right⟩ = η ⟨x.left,b i x.right⟩
  rw [SemidirectProduct.mk_eq_inl_mul_inr,SemidirectProduct.mk_eq_inl_mul_inr,map_mul,map_mul]
  exact congrArg (_ * ·) (DFunLike.congr_fun (hj.trans h'.symm) x.right)

lemma agrees_inverse (h : Agrees α β u b) :
    Agrees β α u (fun i => (b i).symm) := by
  intro F _ _ η
  filter_upwards [h F η] with i hi g a
  simpa using (hi ((b i).symm g) a).symm

lemma genus [Group.FG W] (h : Agrees α β u b) :
    Nonempty (Hat (Ext α) ≅ Hat (Ext β)) := by
  apply (consistent α β u b h).completion_iso (consistent _ _ _ _ (agrees_inverse α β u b h))
  · intro i x; simp [change]
  · intro i x; simp [change]

end ProfiniteFibres.Dilation
