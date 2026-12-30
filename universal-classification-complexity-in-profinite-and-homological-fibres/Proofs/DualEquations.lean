module

public import Proofs.Equations

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical

open Finsupp
variable {M N X Y : Type} [AddCommGroup M] [AddCommGroup N]

def atValue (x : M) : (X →₀ ℤ) →ₗ[ℤ] ((X × M) →₀ ℤ) :=
  linearCombination ℤ (fun i => single (i,x) 1)

lemma atValue_apply (f : X → M →+ N) (r : X →₀ ℤ) (x : M) :
    linearCombination ℤ (fun p : X × M => f p.1 p.2) (atValue x r) =
      linearCombination ℤ f r x := by
  let a : (M →+ N) →+ N := AddMonoidHom.mk' (fun g => g x) (fun _ _ => rfl)
  have he : (linearCombination ℤ (fun p : X × M => f p.1 p.2)).comp (atValue x) =
      a.toIntLinearMap.comp (linearCombination ℤ f) := by
    apply lhom_ext'
    intro i; ext; simp [atValue,a]
  exact DFunLike.congr_fun he r

instance solves_hom [Module.Injective ℤ N] : Solves (M →+ N) where
  all {X Y} R y h := by
    let T := (Y × M) ⊕ X × M × M
    let V : T → ((X × M) →₀ ℤ) := Sum.elim (fun p => atValue p.2 (R p.1))
      (fun p => single (p.1,p.2.1+p.2.2) 1 - single (p.1,p.2.1) 1 - single (p.1,p.2.2) 1)
    let w : T → N := Sum.elim (fun p => y p.1 p.2) (fun _ => 0)
    have hh (S : Finset T) : ∃ f : X × M → N, ∀ i ∈ S, linearCombination ℤ f (V i) = w i := by
      let F : T → Finset Y := Sum.elim (fun p => {p.1}) (fun _ => ∅)
      obtain ⟨f,hf⟩ := h (S.biUnion F)
      refine ⟨fun p => f p.1 p.2,?_⟩
      rintro (⟨i,x⟩|⟨a,x,b⟩) hs
      · change linearCombination ℤ _ (atValue x (R i)) = y i x
        rw [atValue_apply,hf i (Finset.mem_biUnion.mpr ⟨_,hs,by simp [F]⟩)]
      simp [V,w]
    obtain ⟨f,hf⟩ := compact V w hh
    have hu (a : X) (x b : M) : f (a,x+b) = f (a,x) + f (a,b) := by
      have hh := hf (Sum.inr (a,x,b))
      simp [V,w,sub_eq_zero] at hh
      exact (sub_eq_iff_eq_add'.mp hh)
    let g (i : X) : M →+ N := AddMonoidHom.mk' (fun x => f (i,x)) (hu i)
    refine ⟨g,?_⟩
    intro i; apply AddMonoidHom.ext
    intro x; rw [← atValue_apply]; exact hf (Sum.inl (i,x))

end ProfiniteFibres.Ordinary
