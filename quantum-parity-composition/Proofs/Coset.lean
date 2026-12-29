module
public import Proofs.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A superposition of the accessible characters in a translated code. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


variable {l : ℕ}

theorem cosine (h : lin D) (s : Finset A) (hl : #{u ∈ D | #(u ∆ s) ≤ r} = l) (p : 0 < l) :
    decision (test D) ((#D-l:ℝ)^2/((#D-l:ℝ)^2+l^2)) r := by
  let K := {u ∈ D | #(u ∆ s) ≤ r}
  let T := K.map (shift s).toEmbedding
  have ht : #T = l := (card_map _).trans hl
  have le (t) (e : t ∈ T) : #t ≤ r := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp e
    simpa [shift,symmDiff_comm s i] using (mem_filter.mp hi).2
  obtain ⟨W,hw,U,v,a,b,c⟩ := synthesis_sum T (by omega) le
  have g (x) : (l:ℝ)*inner v (U x v) = mask s x * ∑ u ∈ K, mask u x := by
    rw [← ht,c,sum_map,mul_sum]
    exact sum_congr rfl fun _ _ => xor _ _ _
  apply adjusted a v b _ _ _ (by positivity)
  · intro x hx
    have e : ∀ i ∈ D, mask i x = 1 := by simpa [test] using hx
    have z := sum_congr (s₁:=K) rfl (fun u hu => e _ (mem_filter.mp hu).1)
    rw [g,z,sum_const,nsmul_eq_mul,mul_one,mul_pow,sq (mask s x),square,one_mul,hl]
  intro x hx
  have sub : K ⊆ D := filter_subset _ _
  have f := sum_sdiff sub (f:=fun i => mask i x)
  rw [complete h,hx] at f
  simp at f
  have y := abs_sum_le_sum_abs (fun i => mask i x) (D \ K)
  simp only [abs_mask,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub,show #K = l from hl,
    Nat.cast_sub (hl ▸ card_le_card sub)] at y
  rw [g,mul_pow,sq (mask s x),square,one_mul,← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← neg_eq_iff_add_eq_zero.mpr f,abs_neg]
  exact y

theorem error_upper (h : lin D) (s : Finset A) (hl : #{u ∈ D | #(u ∆ s) ≤ r} = l) (p : 0 < l) :
    error (test D) r ≤ (#D-l:ℝ)^2/((#D-l:ℝ)^2+l^2) :=
  csInf_le ⟨0,fun _ e => e.1⟩ ⟨by positivity,cosine h s hl p⟩

theorem sharp (h : lin D) (hm : ∀ s : Finset A, ∃ u ∈ D, r < #(u ∆ s))
    (hd : 1 < #D) : (1:ℝ)/(1+(#D-1:ℝ)^2) ≤ error (test D) r := by
  have e (s : Finset A) : #{u ∈ D | #(u ∆ s) ≤ r} ≤ #D-1 := by
    obtain ⟨u,hu,he⟩ := hm s
    have p : {v ∈ D | #(v ∆ s) ≤ r} ⊂ D :=
      ⟨filter_subset _ _,fun f => he.not_ge (mem_filter.mp (f hu)).2⟩
    have := card_lt_card p
    omega
  have g := error_lower h e (Nat.sub_le _ _) hd
  rw [Nat.cast_sub hd.le,Nat.cast_one,sub_sub_cancel,← sq] at g
  exact g

theorem exact_degree (h : lin D) (hh : ∀ s ∈ D, #s ≤ q)
    (B : Type) [Fintype B] (u : Fintype.card B ≤ q) :
    sos (xorFn (test D) (parity B)) q := by
  let g (x : Cube (A ⊕ B)) := sign (test D (x ∘ Sum.inl))
  have p := card_pos.mpr (show D.Nonempty from ⟨∅,h.1⟩)
  have he : g = (fun _ => 1) - (2/(#D:ℝ)) • ∑ s ∈ D, fun x => mask s (x ∘ Sum.inl) := by
    ext x;rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,complete h]
    unfold g
    cases e : test D (x ∘ Sum.inl)
    · simp
    simp [div_mul_cancel₀ _ (show (#D:ℝ) ≠ 0 by positivity)];ring
  have hg : g ∈ low (A ⊕ B) (q+1) := by
    rw [he]
    apply Submodule.sub_mem _ (low_mono (Nat.succ_pos q) (low_constant _))
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i hi
    exact low_mono (Nat.succ_le_succ (hh i hi))
      (low_prod i (fun j (x : Cube (A ⊕ B)) => sign (x (.inl j))) (fun j => low_bit _))
  apply sos_amplitude hg
    (low_mono (Nat.succ_le_succ ((card_univ (α:=B)).le.trans u))
      (low_prod univ (fun j (x : Cube (A ⊕ B)) => sign (x (.inr j))) (fun j => low_bit _)))
  · intro x;exact sign_mul _
  · exact bits_square _
  intro x;unfold xorFn g;rw [sign_xor,parity_sign];rfl

end Code
end ParityComposition
