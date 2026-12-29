module

public import Proofs.Stack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A coherent test of a family of parity checks. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A W : Type} [Fintype W] [Nonempty W] {q r s t : ℕ} {a b : ℝ}
  {F G : Cube A → Prop} {g : Cube A → W → Bit}

def Verifies (s q : ℕ) (a : ℝ) (F : Cube A → Prop) : Prop :=
  ∃ p, circuit s q p ∧ (∀ x, F x → p x = 0) ∧ (∀ x, ¬ F x → p x ≤ -a)

theorem Verifies.weaken (h : Verifies s q a F) (le : a ≥ b) (hs : s ≤ t) (hq : q ≤ r) :
    Verifies t r b F := by
  obtain ⟨p,hp,hy,hn⟩ := h
  exact ⟨p,hp.enlarge hs hq,hy,fun x hx => (hn x hx).trans (neg_le_neg le)⟩

theorem Verifies.and (h : Verifies s q a F) (h' : Verifies t r a G) (ha : 0 ≤ a) :
    Verifies (s+t) (q+r) (a/2) (fun x => F x ∧ G x) := by
  obtain ⟨p,hp,hy,hn⟩ := h
  obtain ⟨z,hz,hy',hn'⟩ := h'
  refine ⟨_,hp.combine hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),?_,?_⟩
  · intro x hx;simp [hy x hx.1,hy' x hx.2]
  intro x hx
  by_cases f : F x <;> by_cases g : G x
  · exact False.elim (hx ⟨f,g⟩)
  · linarith [hy x f,hn' x g]
  · linarith [hn x f,hy' x g]
  linarith [hn x f,hn' x g]

def checks (q : ℕ) (g : Cube A → W → Bit) :=
  ∀ v : W → ℝ, inner v v = 1 → Sparse A W q (fun x i => sign (g x i)*v i)

omit [Nonempty W] in
theorem checks.first (p : W → A) (hp : Function.Injective p) :
    checks 1 (fun x i => x (p i)) := by
  intro v hv
  refine (Sparse.start v hv).query (fun i => some (p i)) ?_
  intro i j _ h k
  exact hp (Option.some.inj (h.trans k.symm))

omit [Nonempty W] in
theorem checks.more (h : checks q g) (p : W → A) (hp : Function.Injective p) :
    checks (q+1) (fun x i => x (p i)+g x i) := by
  intro v hv
  simp only [sign_add,mul_assoc]
  refine (h v hv).query (fun i => some (p i)) ?_
  intro i j _ h k
  exact hp (Option.some.inj (h.trans k.symm))

theorem checks.test (h : checks q g) :
    Verifies (2*Fintype.card W+1) q (1/Fintype.card W) (fun x => ∀ i, g x i = 0) := by
  let n : ℝ := Fintype.card W
  let c := (Real.sqrt n)⁻¹
  have hn : 0 < n := by unfold n;positivity
  have eq : c*c = 1/n := by rw [← mul_inv,Real.mul_self_sqrt hn.le,one_div]
  let v : W → ℝ := fun _ => c
  have hv : inner v v = 1 := by
    simp only [inner,v,eq,sum_const,card_univ,nsmul_eq_mul]
    change n * (1/n) = 1
    field_simp
  have z : circuit (2*Fintype.card W) q (fun x => (∑ i, sign (g x i))/n) := by
    refine compare_phase (h _ hv) _ hv ?_
    intro x
    simp only [inner,v,mul_assoc,eq,← div_eq_mul_one_div,← sum_div]
  refine ⟨_,z.combine (circuit.constant 1) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),?_,?_⟩
  · intro x hx
    simp only [hx,sign_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,sign_one]
    change 1/2*(n/n)+(1-1/2)*(-1) = 0
    rw [div_self hn.ne'];ring
  intro x hx
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  have he : 2 ≤ ∑ i, (1-sign (g x i)) := by
    refine le_trans ?_ (single_le_sum (f:=fun i => 1-sign (g x i)) ?_ (mem_univ j))
    · rw [(bit_cases _).resolve_left hj,sign_one];norm_num
    intro i _
    exact sub_nonneg.mpr (by rw [← abs_sign (g x i)];exact le_abs_self _)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  change 2 ≤ n - _ at he
  rw [sign_one]
  change _ ≤ -(1/n)
  field_simp
  linarith

end WeakQueries
