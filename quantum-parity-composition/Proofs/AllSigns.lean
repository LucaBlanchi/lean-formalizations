module

public import Proofs.Transitive
import Mathlib.Tactic.Linarith

/-! A one-query coherent switch and the phase bound for all signs. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A : Type} [Fintype W] [Fintype A] {q : ℕ}

def negative (M : Gate W) : Op W := (2:ℝ)⁻¹ • (LinearMap.id - M.act)

theorem negative_eq (M : Gate W) (v : Vec W) : negative M v = (2:ℝ)⁻¹ • (v-M.act v) := rfl

def conditional (i : A) (M : Gate W) (hM : ∀ v, M.act (M.act v) = v) : Oracle A W where
  part j := if i=j then negative M else 0
  adj j u v := by
    by_cases h : i=j
    · have he := M.preserve u (M.act v)
      rw [hM] at he
      simp [h,negative_eq,he]
    simp [h]
  idem j v := by
    by_cases h : i=j
    · simp only [h,↓reduceIte,negative_eq,map_smul,map_sub,hM]
      ext k;simp;ring
    simp [h]
  disjoint j k h v := by by_cases e : i=j <;>simp [e,h]

theorem conditional_step (i : A) (M : Gate W) (hM : ∀ v, M.act (M.act v) = v)
    (x : Cube A) (u : Vec W) :
    (conditional i M hM).step x u = if x i then M.act u else u := by
  rw [Oracle.step,sum_eq_single i]
  · cases h : x i <;>simp [conditional,negative_eq]
    ext;simp;ring
  · intro j _ hj;simp [conditional,Ne.symm hj]
  · simp

def Clean (W : Type) [Fintype W] (a : Vec W) (q : ℕ) (g : Cube A → Bool) :=
  ∃ U, Circuit A W q U ∧ ∀ x, U x a = sign (g x) • a

theorem single_clean (i : A) (g : Cube A → Bool) (hg : ∀ x y, x i = y i → g x = g y) :
    Clean Unit 1 1 g := by
  let b := g fun _ => false
  let c := g fun _ => true
  let M : Gate Unit := ⟨sign b • LinearMap.id,by
    intro u v
    change inner (sign b • u) (sign b • v) = _
    rw [scale_left,scale_right,← mul_assoc,sign_mul,one_mul]⟩
  let P := Oracle.single i (fun _ : Unit => Bool.xor b c)
  refine ⟨_,(Circuit.start.free M).query P,fun x => ?_⟩
  have he : g x = if x i then c else b := by
    cases h : x i <;>simp <;>exact hg _ _ h
  ext j
  rw [he,single_step]
  unfold M;cases x i <;> cases b <;>cases c <;>simp

theorem switch (i : A) (a : Vec W) (f g : Cube A → Bool) (hf : Clean W a q f) (hg : Clean W a q g) :
    Clean (Bool × W) (tensor (basis false) a) (q+2) (fun x => if x i then g x else f x) := by
  obtain ⟨V,hV,hv⟩ := hf
  obtain ⟨U,hU,hu⟩ := hg
  let R (b : Bool) := if b then U else V
  have hR : ∀ b, Circuit A W q (R b) := by intro b;cases b;exact hV;exact hU
  let P := conditional i (swap W) swap_twice
  have h := ((Circuit.start.query P).append (bundled R hR)).query P
  rw [add_comm 1] at h
  refine ⟨_,h,fun x => ?_⟩
  have eq (b : Bool) : bundle R x (tensor (basis b) a) =
      sign (if b then g x else f x) • tensor (basis b) a := by
    ext ⟨c,j⟩
    change R c x (basis b c • a) j = _
    by_cases e : c=b
    · subst c;cases b <;>simp [basis,R,hu,hv,tensor]
    obtain ⟨G,hG⟩ := (hR c).gate x
    rw [hG];simp [basis,e,tensor]
  have es : (swap W).act (tensor (basis false) a) = tensor (basis true) a := by
    ext ⟨c,j⟩;cases c <;> simp [swap,tensor,basis]
  unfold P
  rw [conditional_step,conditional_step]
  cases hx : x i
  · simpa [hx] using eq false
  · simp only [hx,↓reduceIte,es,eq,map_smul]
    rw [← es,swap_twice]

theorem all_signs {s : Finset A} (h : s.Nonempty) :
    ∃ (W : Type) (_ : Fintype W) (a : Vec W), inner a a = 1 ∧
      ∀ g : Cube A → Bool, (∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) → Clean W a (2*#s-1) g := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj]
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      refine ⟨Unit,inferInstance,1,by simp [inner],fun g hg => ?_⟩
      simp only [card_empty]
      exact single_clean j g (fun x y h => hg x y (by simpa))
    obtain ⟨W,hw,a,ha,hh⟩ := ih h
    refine ⟨Bool × W,inferInstance,tensor (basis false) a,by rw [tensor_inner,basis_norm,ha,mul_one],
      fun g hg => ?_⟩
    let t (b : Bool) (x : Cube A) := g (Function.update x j b)
    have ht (b : Bool) : Clean W a (2*#s-1) (t b) := by
      apply hh
      intro x y he
      apply hg
      intro i hi
      by_cases h : i=j
      · simp [h]
      rw [Function.update_of_ne h,Function.update_of_ne h]
      exact he i ((mem_insert.mp hi).resolve_left h)
    have hcard := card_pos.mpr h
    rw [show 2*(#s+1)-1=2*#s-1+2 by omega]
    convert switch j a _ _ (ht false) (ht true) using 1
    ext x
    have e : t (x j) x = g x := by simp [t]
    cases he : x j <;>rw [he] at e <;>simp [e]

theorem universal_phase (g : Cube A → Bool) [Nonempty A] : L₀ g ≤ 2*Fintype.card A-1 := by
  obtain ⟨W,hw,a,ha,hh⟩ := all_signs (s:=univ) (A:=A) univ_nonempty
  obtain ⟨U,hU,hu⟩ := hh g (fun x y h => congrArg g (funext fun i => h i (mem_univ i)))
  exact Nat.sInf_le (s:={n | phase g n}) ⟨W,hw,U,a,a,hU,ha,ha,hu⟩

end ParityComposition
