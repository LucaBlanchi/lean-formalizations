module

public import Proofs.Slots

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

abbrev product (K L : Family) : Family where
  obj n := K.obj n × L.obj n
  res x f := (K.res x.1 f,L.res x.2 f)
  identity _ := by simp [K.identity,L.identity]
  compose _ _ _ := by simp [K.compose,L.compose]

variable {K L : Family} {p q : ℕ}

def AW (f : Co K (p+1)) (g : Co L (q+1)) : Co (product K L) (p+q+1) :=
  Finsupp.linearCombination ℝ (fun z : K.obj (p+q+1) × L.obj (p+q+1) =>
    f (basis (K.res z.1 (front p q))) * g (basis (L.res z.2 (back p q))))

theorem AW_basis (f : Co K (p+1)) (g : Co L (q+1))
    (z : (product K L).obj (p+q+1)) : AW f g (basis z) =
    f (basis (K.res z.1 (front p q))) * g (basis (L.res z.2 (back p q))) := by
  unfold AW basis
  rw [Finsupp.linearCombination_single,one_smul]

theorem AW_closed_basis (f : Co K (p+1)) (g : Co L (q+1)) (hf : Closed f) (hg : Closed g)
    (x : K.obj (p+q+2)) (y : L.obj (p+q+2)) :
    AW f g (bd (product K L) _ (basis (x,y))) = 0 := by
  let A (i : Fin (p+2)) := f (basis (K.res x (bigLeft p q ∘ i.succAbove)))
  let B (i : Fin (q+2)) := g (basis (L.res y (bigRight p q ∘ i.succAbove)))
  have a : ∑ i : Fin (p+2), (-1:ℝ)^i.val * A i = 0 := by
    have e := hf (basis (K.res x (bigLeft p q)))
    simpa only [bd_basis,map_sum,map_smul,smul_eq_mul,K.compose] using e
  have b : ∑ i : Fin (q+2), (-1:ℝ)^i.val * B i = 0 := by
    have e := hg (basis (L.res y (bigRight p q)))
    simpa only [bd_basis,map_sum,map_smul,smul_eq_mul,L.compose] using e
  rw [Fin.sum_univ_castSucc,Fin.val_last,add_eq_zero_iff_eq_neg] at a
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,add_comm,add_eq_zero_iff_eq_neg] at b
  rw [bd_basis,map_sum,sum_split p q]
  have e1 (i : Fin (p+1)) :
      AW f g ((-1:ℝ)^(early p q i).val • basis ((product K L).res (x,y) (early p q i).succAbove)) =
      (-1:ℝ)^i.val * A i.castSucc * B 0 := by
    rw [map_smul,smul_eq_mul,AW_basis]
    simp only [K.compose,L.compose,early_front,early_back,A,B,mul_assoc]
    rfl
  have e2 (j : Fin (q+1)) :
      AW f g ((-1:ℝ)^(late p q j).val • basis ((product K L).res (x,y) (late p q j).succAbove)) =
      ((-1:ℝ)^p * A (Fin.last (p+1))) * ((-1:ℝ)^j.succ.val * B j.succ) := by
    rw [map_smul,smul_eq_mul,AW_basis]
    simp only [K.compose,L.compose,late_front,late_back,A,B]
    rw [show (late p q j).val = p + j.succ.val by simp [late]; omega,pow_add]
    ring
  simp only [Fin.val_castSucc] at a
  simp_rw [e1,e2]
  rw [← sum_mul,← mul_sum,a,b,pow_succ]
  ring

theorem AW_closed (f : Co K (p+1)) (g : Co L (q+1)) (hf : Closed f) (hg : Closed g) :
    Closed (AW f g) := by
  have h : (AW f g).comp (bd (product K L) (p+q+1)) = 0 :=
    lin_ext fun z => AW_closed_basis f g hf hg z.1 z.2
  exact fun x => DFunLike.congr_fun h x

theorem AW_alt_cup (f : Co K (p+1)) (g : Co L (q+1))
    (z : (product K L).obj (p+q+1)) :
    alternating (AW f g) (basis z) =
      cup (evaluate f z.1 (front p q)) (evaluate g z.2 (back p q)) := by
  rw [alternating,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_eq_mul,
    cup,div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [map_smul,smul_eq_mul,AW_basis]
  simp only [K.compose,L.compose,evaluate,sgn]
  ring

theorem AW_bound (hp : 2 ≤ p) (hq : 2 ≤ q)
    (f : Co K (p+1)) (g : Co L (q+1)) (hf : Closed f) (hg : Closed g)
    (bf : BoundedBy f 1) (bg : BoundedBy g 1) :
    BoundedBy (alternating (AW (alternating f) (alternating g)))
      (if p = 2 ∧ q = 2 then 2 / 3 else 3 / 5) := by
  intro z
  rw [AW_alt_cup]
  have a := eval_face f hf bf z.1 (front p q)
  have b := eval_face g hg bg z.2 (back p q)
  rw [back_mem] at b
  have h : (univ.map (front p q))ᶜ.card = q := by
    rw [card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  have t : seam p q ∈ univ.map (front p q) := (front_mem p q _).mpr le_rfl
  exact local_bound p q hp hq (by simp) h t a b

end
end ProductVolume.Singular
