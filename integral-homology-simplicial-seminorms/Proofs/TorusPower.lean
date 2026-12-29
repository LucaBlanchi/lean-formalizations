module

public import Proofs.Obstruction

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Diagonal
noncomputable section

variable {E : Type} [Group E]

def tile (a b c : E) := averaged ![1,a,a*b,a*b*c]

def strip (a b c : E) := tile a c b - tile a b c - tile c a b

theorem norm_tile (a b c : E) : ‖tile a b c‖ ≤ 1 := by
  rw [tile,averaged_eq]
  exact signed_bound _

theorem norm_strip (a b c : E) : ‖strip a b c‖ ≤ 3 := by
  unfold strip
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_tile _ _ _) (norm_tile _ _ _))) (norm_tile _ _ _)).trans (by norm_num))

theorem tile_boundary (a b c : E) : Bar.bd E 2 (tile a b c) =
    averaged ![1,b,b*c] - averaged ![1,a*b,a*b*c] +
      averaged ![1,a,a*(b*c)] - averaged ![1,a,a*b] := by
  let t := ![1,a,a*b,a*b*c]
  have h₀ : t ∘ (0 : Fin 4).succAbove = fun i => a * (![1,b,b*c] : Fin 3 → E) i := by
    funext i;fin_cases i
    · exact (mul_one a).symm
    · rfl
    · exact mul_assoc _ _ _
  have h₁ : t ∘ (1 : Fin 4).succAbove = ![1,a*b,a*b*c] := by funext i;fin_cases i <;> rfl
  have h₂ : t ∘ (2 : Fin 4).succAbove = ![1,a,a*(b*c)] := by
    funext i;fin_cases i
    · rfl
    · rfl
    · exact mul_assoc _ _ _
  have h₃ : t ∘ (3 : Fin 4).succAbove = ![1,a,a*b] := by funext i;fin_cases i <;> rfl
  change Bar.bd E 2 (averaged t) = _
  rw [averaged_eq,← Bar.Averager.alt_bd,Bar.bd_gen,Fin.sum_univ_four,
    h₀,h₁,h₂,h₃,Bar.gen_inv a ![1,b,b*c]]
  simp only [averaged_eq,map_add,map_smul]
  norm_num [sub_eq_add_neg]

theorem strip_boundary {a b c : E} (ha : Commute a c) (hb : Commute b c) :
    Bar.bd E 2 (strip a b c) = mark (a*b) c - mark a c - mark b c := by
  simp only [strip,map_sub,tile_boundary,mark,← mul_assoc,ha.eq,hb.eq]
  have hh : c * a * b = a * b * c := by rw [← ha.eq,mul_assoc,← hb.eq,mul_assoc]
  simp only [hh]
  abel

theorem unfold_power {x y : E} (h : Commute x y) (n : ℕ) :
    ∃ w : Bar.C E 3, Bar.bd E 2 w = mark (x^(n+1)) y - ((n:ℝ)+1) • mark x y ∧
      ‖w‖ ≤ (n:ℝ)*3 := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw,hn⟩ := ih
    refine ⟨w+strip (x^(n+1)) x y,?_,?_⟩
    · rw [map_add,hw,strip_boundary (h.pow_left _) h,pow_succ x (n+1),
        Nat.cast_succ,add_smul ((n:ℝ)+1) 1,one_smul]
      abel
    · exact (norm_add_le _ _).trans ((add_le_add hn (norm_strip _ _ _)).trans (by
        rw [Nat.cast_succ];linarith))

/-- The single geometric input. It suffices to find one torus
with filling norm strictly above three. -/
def Expensive (E : Type) [Group E] := ∃ x y : E, Commute x y ∧
  (∃ w, Bar.bd E 2 w = mark x y) ∧ ∃ c : ℝ, 3 < c ∧
    ∀ w, Bar.bd E 2 w = mark x y → c ≤ ‖w‖

theorem costly_of_expensive (h : Expensive E) : Costly E := by
  obtain ⟨x,y,hxy,⟨w,hw⟩,c,hc,hl⟩ := h
  intro n
  obtain ⟨m,hm⟩ := exists_nat_gt ((n:ℝ)/(c-3))
  obtain ⟨v,hv,hv'⟩ := unfold_power hxy m
  refine ⟨x^(m+1),y,hxy.pow_left _,⟨v+((m:ℝ)+1) • w,by rw [map_add,map_smul,hw,hv,sub_add_cancel]⟩,?_⟩
  intro z hz
  have hp : (0:ℝ) < m + 1 := by positivity
  have he : Bar.bd E 2 ((((m:ℝ)+1)⁻¹) • (z-v)) = mark x y := by
    rw [map_smul,map_sub,hz,hv,sub_sub_cancel,inv_smul_smul₀ hp.ne']
  have hh := hl _ he
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,le_inv_mul_iff₀ hp] at hh
  have hh' := hh.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hv'))
  have := (div_lt_iff₀ (sub_pos.mpr hc)).mp hm
  linarith

theorem degree_three [Countable E] (hc : Expensive E) :
    ∃ K : Type, ∃ _ : Group K, (∃ π : Digits.FTwo →* K, Function.Surjective π) ∧
      ∃ T : Seq →ₗᵢ[ℝ] EH (Bar.bd K 2), ∀ (a : Seq) (J : Type) [Group J]
        [Group.IsFinitelyPresented J] (u : K →* J) (X : EH (Bar.bd J 2)),
        ‖a‖ ≤ ‖T a - pull u X‖ := by
  exact obstruction (costly_of_expensive hc)

end
end ZeroSeminorm.Obstruction
