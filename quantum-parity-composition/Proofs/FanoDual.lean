module

public import Proofs.FanoPhase
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith

/-! On the support where all seven line parities agree, a low-degree
character misses either a selector or an entire line. Flipping that
selector or line negates the target while preserving the character. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Fano
open Finset
open scoped Classical
variable {k n : ℕ}

theorem avoids_small (T : Finset (Fin 7)) (h : #T ≤ 2) : ∃ l,∀ j,line l j ∉ T := by
  have e : #T = 0 ∨ #T = 1 ∨ #T = 2 := by omega
  rcases e with e|e|e
  · exact ⟨0,fun j => by simp [card_eq_zero.mp e]⟩
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    obtain ⟨l,hl⟩ := avoids i i
    exact ⟨l,fun j => by simpa using (hl j).1⟩
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp e
  obtain ⟨l,hl⟩ := avoids i j
  exact ⟨l,fun j => by simpa using hl j⟩

theorem omitted (a : Fin n → Bits k) (h : n < 9+k) :
    (∃ i : Select k,∀ j,a j ≠ Sum.inl i) ∨ (∃ l,∀ i j,a j ≠ Sum.inr (line l i)) := by
  by_cases e : ∃ i : Select k,∀ j,a j ≠ Sum.inl i
  · exact Or.inl e
  push Not at e
  let T := univ.image a
  have ht : T.toLeft = univ := eq_univ_of_forall (fun i => by simp [T,e i])
  have b : #T ≤ n := card_image_le.trans (by simp)
  have he : #T.toLeft + #T.toRight = #T := card_toLeft_add_card_toRight
  rw [ht,card_univ] at he
  simp [Select] at he
  obtain ⟨l,hl⟩ := avoids_small T.toRight (by omega)
  exact Or.inr ⟨l,fun i j he => hl i (mem_toRight.mpr (mem_image.mpr ⟨j,mem_univ _,he⟩))⟩

def row (x : Cube (Bits k)) (i : Fin 7) := sign (parity _ (x ∘ Sum.inr ∘ line i))
def agree (x : Cube (Bits k)) := ∀ i,row x i = row x 0

def translate (l : Fin 7) : Cube (Bits k) ≃ Cube (Bits k) where
  toFun x := Sum.elim (x ∘ Sum.inl) (fun i => Bool.xor (x (.inr i)) (onLine l i))
  invFun x := Sum.elim (x ∘ Sum.inl) (fun i => Bool.xor (x (.inr i)) (onLine l i))
  left_inv x := by ext (i|i) <;>simp
  right_inv x := by ext (i|i) <;>simp

theorem negate_row (x : Cube (Bits k)) (l m : Fin 7) :
    row (translate l x) m = -row x m := by
  have e : (∏ j,sign (onLine l (line m j))) = -1 := by
    simpa [sign_xor,Fin.prod_univ_succ] using congrArg sign (odd_inter l m)
  simp only [row,parity_sign,Function.comp_apply,translate,Equiv.coe_fn_mk,Sum.elim_inr,sign_xor,
    prod_mul_distrib,e,mul_neg_one]

def dualMass (x : Cube (Bits k)) :=
  if agree x then sign (parity _ (x ∘ Sum.inl))*row x 0 else 0

theorem mass_flip (x : Cube (Bits k)) (i : Select k) :
    dualMass (flip (Sum.inl i) x) = -dualMass x := by
  have a : (flip (Sum.inl i) x) ∘ Sum.inl = flip i (x ∘ Sum.inl) := by
    funext j;simp [flip]
  have e : row (flip (Sum.inl i) x) = row x := by funext j;simp [row,Function.comp_def,flip]
  simp [dualMass,a,e,agree,parity_flip]
  split <;>rename_i h <;>simp only [h,forall_const,ite_true,ite_false,neg_zero]

theorem mass_translate (x : Cube (Bits k)) (l : Fin 7) :
    dualMass (translate l x) = -dualMass x := by
  have a : (translate l x) ∘ Sum.inl = x ∘ Sum.inl := rfl
  simp [dualMass,a,agree,negate_row]
  split <;>rename_i h <;>simp only [h,forall_const,ite_true,ite_false,neg_zero]

theorem cancel (a : Fin n → Bits k) (h : n < 9+k) : inner dualMass (character a) = 0 := by
  suffices ∃ e : Cube (Bits k) ≃ Cube (Bits k),
      (∀ x,dualMass (e x) = -dualMass x) ∧ (∀ x j,e x (a j) = x (a j)) by
    obtain ⟨e,he,hf⟩ := this
    have eq := e.sum_comp (fun x => dualMass x * character a x)
    simp only [character,he,hf,neg_mul,sum_neg_distrib] at eq
    unfold inner character
    linarith
  rcases omitted a h with ⟨i,hi⟩|⟨l,hl⟩
  · exact ⟨flip (Sum.inl i),fun x => mass_flip x i,fun x j => by simp [flip,hi j]⟩
  refine ⟨translate l,fun x => mass_translate x l,fun x j => ?_⟩
  cases e : a j with
  | inl i => rfl
  | inr i =>
    have u : ¬∃ z,line l z = i := fun ⟨z,hz⟩ => hl z j (by rw [e,hz])
    simp [translate,onLine,u]

theorem annihilate {u : Vec (Cube (Bits k))} (h : u ∈ low _ (9+k)) : inner dualMass u = 0 := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h g => rw [add_right,h,g,add_zero]
  | smul _ _ _ h => rw [scale_right,h,mul_zero]
  | mem u hu => obtain ⟨n,hn,a,rfl⟩ := hu;exact cancel a hn

theorem cost (k : ℕ) (s : Cube (Fin 3) → Fin 7) :
    td (block k s) = 9+k ∧ L₀ (block k s) = 9+k := by
  have lo : 9+k ≤ td (block k s) := by
    obtain ⟨ε,hε,he,e⟩ := td_attained (block k s)
    obtain ⟨u,hu,hs⟩ := witness (ampl_L (block k s) hε) he
    by_contra! h
    have eq (x : Cube (Bits k)) (ha : agree x) : dualMass x = sign (block k s x) := by
      rw [dualMass,ite_eq_left ha,block,sign_xor]
      exact congrArg (_*·) (ha _).symm
    have hp : 0 < inner dualMass u := by
      apply sum_pos'
      · intro x _
        by_cases ha : agree x
        · rw [eq x ha];exact (hs x).le
        simp [dualMass,ha]
      let z : Cube (Bits k) := fun _ => false
      have ha : agree z := fun _ => rfl
      exact ⟨z,mem_univ _,by rw [eq z ha];exact hs z⟩
    exact hp.ne' (annihilate (low_mono (by omega) hu))
  have hi := (ampl_iff (le_refl 0)).mp (phase_iff.mp (phase_upper k s))
  have hm := td_lower (block k s) (le_refl 0) (by norm_num)
  rw [L_zero] at hi hm
  omega

end ParityComposition.Fano
