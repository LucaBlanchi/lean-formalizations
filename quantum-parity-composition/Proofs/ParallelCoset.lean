module
public import Proofs.Parallel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Decision by a real projective measurement with an adjustable acceptance coefficient. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


omit [DecidableEq A] in
theorem parallel_adjusted (s : W → Finset A) (hs : ∀ i,#(s i) ≤ q) (v : Vec W)
    (hv : inner v v = 1) (f : Cube A → Bool) (m l : ℝ) (hl : 0 < l)
    (yes : ∀ x, f x = true → (l * inner v (batch s x v))^2 = l^2)
    (no : ∀ x, f x = false → (l * inner v (batch s x v))^2 ≤ m^2) :
    parallel f (m^2/(m^2+l^2)) q := by
  let b : Vec Bool := fun z => if z then l else m
  have h₀ : inner b b = m^2+l^2 := by simp [inner,b,sq,add_comm]
  have z : 0 < m^2+l^2 := by positivity
  have hb : b ≠ 0 := by intro e;rw [e,zero_left] at h₀;linarith
  obtain ⟨_,hn⟩ := normalize hb
  let B (i : Bool × W) := s i.2
  let V := batch B
  have hV := batch_circuit B (q:=q) (fun i => hs _)
  have e (x : Cube A) (y : Vec Bool) (v : Vec W) :
      V x (tensor y v) = tensor y (batch s x v) := by
    ext i; simp [V,B,batch,tensor,mul_left_comm]
  let c := tensor (factor b • b) v
  let u := tensor (basis true) v
  have hc : inner c c = 1 := by rw [tensor_inner,hn,hv,one_mul]
  have hu : inner u u = 1 := by rw [tensor_inner,basis_norm,hv,one_mul]
  refine ⟨_,inferInstance,B,c,reflector u hu,(fun i => hs _),hc,reflect_twice u hu,fun x => ?_⟩
  have g : inner u (V x c) = factor b * (l * inner v (batch s x v)) := by
    unfold c u;rw [e,tensor_inner,basis_left,Pi.smul_apply,smul_eq_mul,mul_assoc];rfl
  change 1-2*_ ≤ sign (f x)*inner (V x c) (V x c-(2:ℝ) • inner u (V x c) • u)
  have he : factor b * factor b = (m^2+l^2)⁻¹ := by
    rw [factor,h₀,← mul_inv,Real.mul_self_sqrt z.le]
  have t : inner u (V x c) * inner u (V x c) = (l * inner v (batch s x v))^2 / (m^2+l^2) := by
    rw [g,mul_mul_mul_comm,he,div_eq_mul_inv,sq (l*_)]
    ring
  rw [sub_right,scale_right,scale_right,symm (V x c) u,t,hV.norm,hc]
  cases hx : f x
  · rw [sign_false]
    field_simp
    linarith [no x hx]
  rw [sign_true,yes x hx]
  field_simp
  linarith


omit [Fintype A] [DecidableEq A] in
theorem batch_sum (T : Finset (Finset A)) (p : 0 < #T) :
    ∃ (v : Vec ↥T),inner v v = 1 ∧ ∀ x,(#T:ℝ) * inner v (batch Subtype.val x v) = ∑ t ∈ T,mask t x := by
  let a := (1:Vec ↥T)
  have g : inner a a = (#T:ℝ) := by simp [a,inner]
  have l : 0 < (#T:ℝ) := by positivity
  have r : a ≠ 0 := by intro e;rw [e,zero_left] at g;linarith
  refine ⟨_,(normalize r).2,fun x => ?_⟩
  have e : batch Subtype.val x (factor a • a) = factor a • batch Subtype.val x a := by
    ext;simp [batch,mul_left_comm]
  rw [e,scale_left,scale_right,←mul_assoc (factor a),factor,←mul_inv,g,
    Real.mul_self_sqrt l.le,←mul_assoc,mul_inv_cancel₀ l.ne',one_mul,inner,←sum_coe_sort T]
  simp [a,batch]

variable {l : ℕ}

theorem parallel_cosine (h : lin D) (s : Finset A) (hl : #{u ∈ D | #(u ∆ s) ≤ r} = l) (p : 0 < l) :
    parallel (test D) ((#D-l:ℝ)^2/((#D-l:ℝ)^2+l^2)) r := by
  let K := {u ∈ D | #(u ∆ s) ≤ r}
  let T := K.map (shift s).toEmbedding
  have ht : #T = l := (card_map _).trans hl
  have le (t) (e : t ∈ T) : #t ≤ r := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp e
    simpa [shift,symmDiff_comm s i] using (mem_filter.mp hi).2
  obtain ⟨v,b,c⟩ := batch_sum T (by omega)
  have g (x) : (l:ℝ)*inner v (batch Subtype.val x v) = mask s x * ∑ u ∈ K, mask u x := by
    rw [← ht,c,sum_map,mul_sum]
    exact sum_congr rfl fun _ _ => xor _ _ _
  apply parallel_adjusted Subtype.val (fun i : ↥T => le _ i.property) v b _ _ _ (by positivity)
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

end Code
end ParityComposition
