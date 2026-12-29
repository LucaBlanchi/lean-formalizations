module

public import Proofs.Dimension

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset Filter
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]

/-- Add p^4 gate dimensions with a variable increment and j independent
copies of the j-th digit test at each j < p. -/
def offset (K : Type) [Field K] (r : ℕ) (b : ℤ_[p]) (M : ℕ) : ℕ :=
  (p^4 + (p-1)*r) + ∑ j ∈ range p, j * Module.finrank K (inputs j false K b b b M)

theorem unit_pm : IsUnit ((p:ℤ_[p])-1) := by
  rw [← Nat.cast_one (R := ℤ_[p]),← Nat.cast_sub hp.out.pos,
    PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff,hp.out.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by have := hp.out.two_le; omega) (by have := hp.out.pos; omega)

variable [NeZero (p : K)] [IsAlgClosed K]

theorem digit_dimension (q : ℕ) [CharP K q] {b : ℤ_[p]} (hb : residue b 1 = 1)
    (j : ℕ) (hj : j < p) (n : ℕ) :
    Module.finrank K (inputs j false K b b b (n+4)) =
    ∑ i ∈ range n, if digitAt b (3+i) = j then p^(4+i) * (p-1) else 0 := by
  rw [dimension j false hj q hb hb hb, show n+4+1=5+n by omega,sum_range_add]
  have h : (∑ i ∈ range 5, if passed j false b b b q i then (p^i).totient else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    exact ite_eq_right (fun h => by have := h.1; omega)
  rw [h,zero_add]
  apply sum_congr rfl
  intro i _
  rw [show 5+i=4+i+1 by omega,Nat.totient_prime_pow_succ hp.out]
  simp [passed,success,show 4+i+1-2=3+i by omega,show 4 < 4+i+1 by omega]

theorem offset_eq (q : ℕ) [CharP K q] {b : ℤ_[p]} (hb : residue b 1 = 1)
    (r n : ℕ) :
    offset K r b (n+4) = (p^4 + (p-1)*r) + p^4*(p-1)*interlace 1 3 (fun _ => b) n := by
  unfold offset
  have he (j : ℕ) (hj : j ∈ range p) :=
    digit_dimension (K := K) q hb j (mem_range.mp hj) n
  congr 1
  apply Eq.trans (sum_congr rfl fun j hj => congrArg (j * ·) (he j hj))
  simp only [interlace,Finset.mul_sum,Fintype.sum_unique, show (default : Fin 1).val=0 by rfl,one_mul,add_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

omit [NeZero (p : K)] [IsAlgClosed K] in
theorem offset_limit (B : ℤ_[p]) :
    ∃ (r : ℕ) (b : ℤ_[p]), r < p^4 ∧ residue b 1 = 1 ∧
      ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K q],
        Tendsto (fun n => (offset K r b (n+4) : ℤ_[p])) atTop (𝓝 B) := by
  obtain ⟨r,w,hr,hw,ht⟩ := common_limit 1 3 4 (by decide) (by decide)
    ((p:ℤ_[p])-1) ((p:ℤ_[p])-1) unit_pm unit_pm ((p:ℤ_[p])^4) B
  refine ⟨r,w 0,hr,hw 0,?_⟩
  intro q hq K f a t
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  have e : (fun _ : Fin 1 => w 0) = w := funext fun i => by rw [Subsingleton.elim i 0]
  simp only [offset_eq q (hw 0), e, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub hp.out.pos,Nat.cast_one] at ht ⊢
  exact ht

/-- Sum of the dimensions of the common part and the three-way test. -/
def tally (K : Type) [Field K] (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) : ℕ :=
  offset K r b M + Module.finrank K (inputs 1 true K w u v M)

omit [NeZero (p : K)] [IsAlgClosed K] in
theorem realization (S : Set ℕ) (z : ℤ) :
    ∃ (r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p]), r < p^4 ∧
      residue b 1=1 ∧ residue w 1=1 ∧ residue u 1=1 ∧ residue v 1=1 ∧
      (∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K q],
        Tendsto (fun n => (tally K r b w u v (n+4) : ℤ_[p])) atTop (𝓝 (y q))) ∧
      Outcome p S z y := by
  obtain ⟨w,u,v,B,y,hw,hu,hv,ht,hO⟩ := realize (p := p) S z
  obtain ⟨r,b,hr,hb,ho⟩ := offset_limit B
  refine ⟨r,b,w,u,v,y,hr,hb,hw,hu,hv,?_,hO⟩
  intro q hq K f a t
  have h := (ht q hq K).comp (tendsto_add_atTop_nat 3)
  have he := ((ho q hq K).sub (tendsto_const_nhds (x := B))).add h
  simp only [Function.comp_def,sub_self,zero_add,← add_assoc,sub_add_cancel] at he
  simpa only [tally,Nat.cast_add] using he

end PadicBetti.Affine
