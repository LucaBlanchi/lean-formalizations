module

public import Proofs.SquareClasses
public import Proofs.FockEstimate

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain
noncomputable section

variable {K : Family} {p q n : ℕ}

def fstSlots (e : n = p+q) (i : Fin (p+1)) : Fin (n+1) := ⟨i.val,by omega⟩
def sndSlots (e : n = p+q) (i : Fin (q+1)) : Fin (n+1) := ⟨p+i.val,by omega⟩

def sameProduct (e : n = p+q) (f : Co K (p+1)) (g : Co K (q+1)) : Co K (n+1) :=
  Finsupp.linearCombination ℝ (fun z : K.obj (n+1) =>
    f (basis (K.res z (fstSlots e))) * g (basis (K.res z (sndSlots e))))

theorem sameProduct_basis (e : n = p+q) (f : Co K (p+1)) (g : Co K (q+1)) (z : K.obj (n+1)) :
    sameProduct e f g (basis z) =
    f (basis (K.res z (fstSlots e))) * g (basis (K.res z (sndSlots e))) := by
  unfold sameProduct basis
  rw [Finsupp.linearCombination_single,one_smul]

theorem sameProduct_closed (e : n = p+q) {f : Co K (p+1)} {g : Co K (q+1)}
    (hf : Closed f) (hg : Closed g) : Closed (sameProduct e f g) := by
  subst n;exact internal_closed hf hg
theorem sameProduct_bounded (e : n = p+q) {f : Co K (p+1)} {g : Co K (q+1)}
    (hf : bounded f) (hg : bounded g) : bounded (sameProduct e f g) := by
  subst n;exact bounded_internal hf hg

theorem sameProduct_d (e : n = p+q) (f : Co K (p+1)) (g : Co K (q+1)) (x : K.obj (n+2)) :
    sameProduct e f g (bd K _ (basis x)) =
    f (bd K _ (basis (K.res x (fstSlots (p:=p+1) (q:=q) (by omega : n+1 = p+1+q))))) *
      g (basis (K.res x (sndSlots (p:=p+1) (q:=q) (by omega : n+1 = p+1+q)))) +
      (-1:ℝ)^p * f (basis (K.res x (fstSlots (p:=p) (q:=q+1) (by omega : n+1 = p+(q+1))))) *
      g (bd K _ (basis (K.res x (sndSlots (p:=p) (q:=q+1) (by omega : n+1 = p+(q+1))))) ) := by
  subst n
  have B : bigRight p q ∘ (0:Fin (q+2)).succAbove =
      sndSlots (p:=p+1) (q:=q) (by omega : p+q+1=p+1+q) := by
    funext j
    rw [Fin.succAbove_zero];apply Fin.ext
    simp [bigRight,sndSlots];omega
  have C : bigLeft p q ∘ (Fin.last (p+1)).succAbove =
      fstSlots (p:=p) (q:=q+1) (by omega : p+q+1=p+(q+1)) := by
    funext j
    rw [Function.comp_apply,Fin.succAbove_last_apply];rfl
  have T := internal_d f g x
  rw [B,C] at T
  exact T

def prepend (f : Co K 3) (g : Co K (n+1)) := sameProduct (n:=n+2) (by omega) f g

theorem prepend_eq {f f' : Co K 3} {g g' : Co K (n+2)}
    (hf : sameClass f f') (hg : sameClass g g') (cf : Closed f') (cg : Closed g)
    (bf : bounded f') (bg : bounded g) :
    sameClass (prepend f g) (prepend f' g') := by
  obtain ⟨u,bu,hu⟩ := hf
  obtain ⟨v,bv,hv⟩ := hg
  let L : Co K (n+3) := sameProduct (n:=n+2) (by omega) u g
  let R : Co K (n+3) := sameProduct (n:=n+2) (by omega) f' v
  refine ⟨L+R,(sameProduct_bounded _ bu bg).add (sameProduct_bounded _ bf bv),?_⟩
  have E : prepend f g - prepend f' g' = (L+R).comp (bd K _) := by
    apply lin_ext;intro z
    unfold L R prepend
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,sameProduct_basis,
      sameProduct_basis,sameProduct_d,sameProduct_d,cg,cf,← hu,← hv]
    ring
  exact fun x => DFunLike.congr_fun E x

end
end ProductVolume.Singular
