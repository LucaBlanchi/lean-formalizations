module

public import Proofs.FockInternal

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain
noncomputable section

variable {K : Family} {m n : ℕ}

def restrict (g : Co K n) (z : K.obj m) : Fock.Form (Fin m) n :=
  fun x => g (basis (K.res z x))

theorem restrict_alternating (g : Co K n) (z : K.obj m) :
    Fock.alternating (restrict (alternating g) z) := by
  intro x σ
  rw [restrict,restrict,← K.compose,eval_perm]

theorem restrict_closed {g : Co K n} (hg : Closed g) (z : K.obj m) :
    Fock.E 1 (restrict g z) = 0 := by
  ext x
  have H := hg (basis (K.res z x))
  rw [bd_basis,map_sum] at H
  simp only [map_smul,smul_eq_mul,K.compose] at H
  rw [Fock.E_apply,Pi.zero_apply]
  simpa only [Pi.one_apply,mul_one,restrict] using H

theorem restrict_alt (g : Co K n) (z : K.obj m) :
    restrict (alternating g) z = (mass n)⁻¹ • Fock.total (restrict g z) := by
  ext x
  rw [restrict,alternating,LinearMap.comp_apply,alt_basis,map_smul,map_sum,smul_eq_mul]
  simp only [map_smul,smul_eq_mul,K.compose,Pi.smul_apply,Fock.total,restrict]

theorem restrict_prepend (f : Co K 3) (g : Co K (n+1)) (z : K.obj m) :
    restrict (alternating (prepend f g)) z =
      Fock.averaged (restrict f z) (restrict g z) := by
  rw [restrict_alt,Fock.averaged]
  congr 2
  ext x
  rw [restrict,prepend,sameProduct_basis,K.compose,K.compose,Fock.path,restrict,restrict]
  have F : x ∘ fstSlots (p:=2) (q:=n) (by omega : n+2=2+n) =
      ![x 0,x 1,x (Fock.slot 0)] := by
    funext j;fin_cases j <;>rfl
  have G : x ∘ sndSlots (p:=2) (q:=n) (by omega : n+2=2+n) = x ∘ Fock.slot := by
    funext j;rw [Function.comp_apply,Function.comp_apply]
    apply congrArg x
    apply Fin.ext;simp [sndSlots,Fock.slot];omega
  rw [F,G]

def aug (K : Family) : Co K 1 := Finsupp.linearCombination ℝ (fun _ => 1)

theorem aug_basis (z : K.obj 1) : aug K (basis z) = 1 := by
  unfold aug basis
  rw [Finsupp.linearCombination_single,one_smul]

theorem aug_closed (K : Family) : Closed (aug K) := by
  have E : (aug K).comp (bd K 1) = 0 := by
    refine lin_ext ?_
    intro z
    rw [LinearMap.comp_apply,bd_basis,map_sum,Fin.sum_univ_succ,Fin.sum_univ_one]
    simp [aug_basis]
  exact fun x => DFunLike.congr_fun E x

/-- Arity is 2r+1 on r factors. The last factor in the input is leftmost. -/
def folded (f : ℕ → Co K 3) : (r : ℕ) → Co K (2*r+1)
  | 0 => aug K
  | r+1 => alternating (prepend (alternating (f r)) (folded f r))

theorem folded_alt (f : ℕ → Co K 3) (r : ℕ) (z : K.obj m) :
    Fock.alternating (restrict (folded f r) z) := by
  cases r with
  | zero =>
    intro x σ
    simp [restrict,folded,aug_basis,show σ=1 by ext;omega,sgn]
  | succ r =>
    rw [folded];exact restrict_alternating _ _

theorem folded_closed {f : ℕ → Co K 3} {r : ℕ} (h : ∀ i < r, Closed (f i)) :
    Closed (folded f r) := by
  induction r with
  | zero => rw [folded];exact aug_closed _
  | succ r ih =>
    rw [folded]
    exact alt_closed _ (sameProduct_closed _ (alt_closed _ (h r (by omega))) (ih fun i hi => h i (by omega)))

end
end ProductVolume.Singular
