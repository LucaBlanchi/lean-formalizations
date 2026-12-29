module
public import Proofs.Encode
public import Mathlib.GroupTheory.Finiteness
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

theorem trivial_on (s : Set ℝ) : On s 1 := fun _ _ => rfl

theorem fragments {f : U} (h : act f 0 = 0) :
    ∃ p q r s : U, On (band 0 (3/4)) p ∧ On (band (1/4) 1) q ∧
        On (band 0 (1/2)) r ∧ On (band (1/2) 1) s ∧ p*q*(r*s) = f := by
  have h1 : act f 1 = 1 := by simpa [h] using act_one f 0
  have H : ∃ p q : U, On (band 0 (3/4)) p ∧ On (band (1/4) 1) q ∧
      act (p*q) (1/2) = act f (1/2) := by
    by_cases hu : act f (1/2) < 3/4
    · obtain ⟨p,hp,e⟩ := bump (by norm_num : (3:ℝ)/4 ≤ 0+1)
        (show (1:ℝ)/2 ∈ Ioo 0 (3/4) by constructor <;> norm_num)
        (show act f (1/2) ∈ Ioo 0 (3/4) from
          ⟨by simpa [h] using inc f (by norm_num : (0:ℝ) < 1/2),hu⟩)
      exact ⟨p,1,hp,trivial_on _,by rw [mul_one,e]⟩
    obtain ⟨q,hq,e⟩ := bump (by norm_num : (1:ℝ) ≤ 1/4+1)
      (show (1:ℝ)/2 ∈ Ioo (1/4) 1 by constructor <;> norm_num)
      (show act f (1/2) ∈ Ioo (1/4) 1 from
        ⟨by linarith,by simpa [h1] using inc f (by norm_num : (1:ℝ)/2 < 1)⟩)
    exact ⟨1,q,trivial_on _,hq,by rw [one_mul,e]⟩
  obtain ⟨p,q,hp,hq,e⟩ := H
  let g := (p*q)⁻¹*f
  have ho : On (band 0 1) (p*q) :=
    (hp.mono (band_mono le_rfl (by norm_num))).mul (hq.mono (band_mono (by norm_num) le_rfl))
  have hg : act g 0 = 0 := by
    unfold g;rw [mul_act,h,ho.inv _ (outside_left (by norm_num))]
  have hh : act g (1/2) = 1/2 := by unfold g;rw [mul_act,← e,inv_act]
  obtain ⟨r,hr,he⟩ := cut (by norm_num) hg hh
  refine ⟨p,q,r,r⁻¹*g,hp,hq,hr,?_,by unfold g;group⟩
  intro x hn
  by_cases hx : x ∈ band 0 (1/2)
  · rw [mul_act,← he x hx,inv_act]
  have h0 : On (band 0 1) g := by simpa only [zero_add] using fixes_band hg
  rw [mul_act]
  by_cases ha : x ∈ band 0 1
  · obtain ⟨n,hL,hU⟩ := ha
    have eq : x=1/2+n := le_antisymm (le_of_not_gt (fun hl => hn ⟨n,hl,hU⟩))
      (le_of_not_gt (fun hu => hx ⟨n,hL,hu⟩))
    rw [show act g x=x by rw [eq,act_add,hh],hr.inv _ hx]
  · rw [h0 _ ha,hr.inv _ hx]

variable {X : Type}
theorem enc_zero {F : ℕ → X → U} (h : ∀ i x, act (F i x) 0 = 0) : Enc F := by
  choose p q r s hp hq hr hs he using fun i x => fragments (h i x)
  rw [← show (fun n => p n * q n * (r n * s n)) = F from funext fun i => funext (he i)]
  exact ((enc_short (by norm_num) (by norm_num) hp).mul
    (enc_short (by norm_num) (by norm_num) hq)).mul
      ((enc_short (by norm_num) (by norm_num) hr).mul (enc_short (by norm_num) (by norm_num) hs))

theorem enc_small {F : ℕ → X → U} (h : ∀ i x, |act (F i x) 0| < 1/3) : Enc F := by
  have H (i : ℕ) (x : X) := bump (by norm_num : (1:ℝ)/3 ≤ -1/3+1)
    (show (0:ℝ) ∈ Ioo (-1/3) (1/3) by constructor <;> norm_num)
    (show act (F i x) 0 ∈ Ioo (-1/3) (1/3) by simpa only [mem_Ioo,neg_div] using abs_lt.mp (h i x))
  choose p hp he using H
  have hq : Enc (fun n => (p n)⁻¹ * F n) := by
    apply enc_zero
    intro i x
    simp only [Pi.mul_apply,Pi.inv_apply,mul_act,← he,inv_act]
  simpa using (enc_short (by norm_num) (by norm_num) hp).mul hq

theorem tr_pow (t : ℝ) (n : ℕ) : tr t ^ n = tr (n*t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,tr_add]

theorem encode {F : ℕ → X → U} (h : ∀ n, ∃ M : ℕ, ∀ x, |act (F n x) 0| ≤ M) :
    Enc F := by
  choose M hM using h
  let k (i : ℕ) := 3*M i + 1
  let t (i : ℕ) (x : X) := act (F i x) 0
  let p (i : ℕ) (x : X) := tr (t i x/k i)
  have hk (i : ℕ) : 0 < (k i:ℝ) := by exact_mod_cast (show 0 < k i by unfold k;omega)
  have he : Enc p := by
    apply enc_small
    intro i x
    rw [show p i x = tr _ from rfl,tr_act,add_zero,abs_div,abs_of_pos (hk i),div_lt_iff₀ (hk i)]
    unfold t k;push_cast;linarith [hM i x]
  have e : (fun i => (p i)^k i) = (fun i x => tr (t i x)) := by
    funext i x
    rw [Pi.pow_apply,tr_pow,mul_div_cancel₀ _ (hk i).ne']
  have hp := he.pow k
  rw [e] at hp
  have hq : Enc (fun n => (fun x => tr (t n x))⁻¹ * F n) := by
    apply enc_zero
    intro i x;simp [t]
  simpa using hp.mul hq

def Limited (f : X → U) := ∃ M : ℕ, ∀ x, |act (f x) 0| ≤ M

theorem bounded_subgroup (X : Type) (S : Set (X → U)) (hc : S.Countable)
    (h : ∀ f ∈ S, Limited f) :
    ∃ H : Subgroup (X → U), H.FG ∧ S ⊆ H := by
  rcases S.eq_empty_or_nonempty with he|hs
  · exact ⟨⊥,(Subgroup.fg_iff _).mpr ⟨∅,by simp⟩,by simp [he]⟩
  obtain ⟨F,rfl⟩ := hc.exists_eq_range hs
  obtain ⟨s,hf⟩ := encode (F := F) (fun n => h (F n) (mem_range_self _))
  exact ⟨Subgroup.closure (s : Set (X → U)),(Subgroup.fg_iff _).mpr ⟨_,rfl,s.finite_toSet⟩,range_subset_iff.mpr hf⟩

end DiagonalAmalgam.Rot
end
