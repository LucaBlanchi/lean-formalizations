module

public import Proofs.FockProducts
public import Proofs.Homology

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}

def pull (f : C(X,Y)) (g : Co (singular Y) n) : Co (singular X) n :=
  g.comp (Chain.bind fun z => basis (f.comp z))

theorem pull_basis (f : C(X,Y)) (g : Co (singular Y) n) (z : (singular X).obj n) :
    pull f g (basis z) = g (basis (f.comp z)) := by
  rw [pull,LinearMap.comp_apply,bind_basis]

theorem pull_closed (f : C(X,Y)) {g : Co (singular Y) n} (h : Closed g) : Closed (pull f g) := by
  have E : (pull f g).comp (bd (singular X) n) = 0 := by
    refine lin_ext ?_
    intro z
    have B := h (basis (f.comp z))
    rw [bd_basis,map_sum] at B
    rw [LinearMap.comp_apply,bd_basis,map_sum]
    simp only [map_smul,smul_eq_mul] at *
    refine Eq.trans (sum_congr rfl fun i _ => ?_) B
    erw [pull_basis];rfl
  exact fun z => DFunLike.congr_fun E z

theorem pull_bound (f : C(X,Y)) {g : Co (singular Y) n} (b : BoundedBy g 1) :
    BoundedBy (pull f g) 1 := fun z => by rw [pull_basis]; exact b _

theorem pull_cups (f : C(X,Y)) (g : ℕ → Co (singular Y) 3) :
    cups (fun i => pull f (g i)) n = pull f (cups g n) := by
  induction n with
  | zero =>
    rw [cups,cups]
    apply lin_ext;intro z
    rw [pull_basis,aug_basis,aug_basis]
  | succ n ih =>
    rw [cups,cups,ih]
    apply lin_ext;intro z
    unfold prepend;erw [pull_basis,sameProduct_basis,sameProduct_basis,pull_basis,pull_basis];rfl

theorem cups_congr {K : Family} {f g : ℕ → Co K 3} (e : ∀ i < n, f i = g i) :
    cups f n = cups g n := by
  induction n with
  | zero => rw [cups,cups]
  | succ n ih => rw [cups,cups,e n (by omega),ih fun i hi => e i (by omega)]

def compTimes (e : n = p+q) (h : 0 < p+q) (a : Hom X p) (b : Hom Y q) : Hom (X × Y) n :=
  e.symm ▸ times h a b

theorem eval_comp (e : n = p+q) (h : 0 < p+q) (a : Hom X p) (b : Hom Y q)
    (f : Co (singular X) (p+1)) (g : Co (singular Y) (q+1))
    (hf : Closed f) (hg : Closed g) :
    sameProduct e (pull ContinuousMap.fst (alternating f)) (pull ContinuousMap.snd g)
      (represent (compTimes e h a b)) = f (represent a) * g (represent b) := by
  subst n
  let c := sameProduct (n:=p+q) rfl
    (pull (ContinuousMap.fst : C(X × Y, X)) (alternating f)) (pull ContinuousMap.snd g)
  have hc : Closed c := sameProduct_closed _
    (pull_closed _ (alt_closed _ hf)) (pull_closed _ hg)
  have T : c.comp (together X Y (p+q+1)) = AW (alternating f) g := by
    apply lin_ext;intro z
    rw [LinearMap.comp_apply,together,bind_basis,AW_basis]
    unfold c
    rw [sameProduct_basis,pull_basis,pull_basis];rfl
  change c (represent (times h a b)) = _
  have E := cl_represent (times h a b)
  obtain ⟨z,hz⟩ := cl_eq.mp E
  have W := hc z
  rw [hz,map_sub,sub_eq_zero,shuffle,← LinearMap.comp_apply,T,AW_cross,
    alternating,LinearMap.comp_apply,alt_cycles f hf _ (represent_cycle a)] at W
  exact W

end
end ProductVolume.Singular
