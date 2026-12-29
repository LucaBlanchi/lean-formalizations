module
public import Proofs.Uniform
public import Proofs.Packing
@[expose] public section
noncomputable section
namespace SimplexRemoval.Stone
open Filter Function Finset Box Topology
open scoped BigOperators
variable {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [Nonempty Y]

omit [Fintype J] [DecidableEq J] [Nonempty Y] in
theorem load_test {Z : Type} [Fintype Z] [DecidableEq Z] (π : J → Y → Z)
    (w : Y → ℝ) (i : J) (g : Z → ℝ) :
    ∑ y, load π w i y * g y = ∑ x, w x * g (π i x) := by
  simp only [load,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem removal (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] {η : ℝ} (p : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type) [Fintype Y] [Nonempty Y] (m A : Family J Y),
      Near m ε → (∀ i, Face i (A i)) → (∀ i, Bit (A i)) → simplex m A < ε →
      ∃ B : Family J Y, (∀ i, Face i (B i)) ∧ (∀ i, Bit (B i)) ∧ (∀ i x, B i x ≤ A i x) ∧
        (∀ x, (∀ i, A i x = 1) → ∃ i, B i x = 1) ∧ (∑ i, 𝔼 x, m i x * B i x) < η := by
  classical
  let M := (Fintype.card J : ℝ)/η
  obtain ⟨ε,r,w⟩ := uniform J (by unfold M; positivity : 0 ≤ M)
  refine ⟨ε,r,?_⟩
  intro Y _ _ m A e f a t
  let y : Y := Classical.arbitrary _
  let π (i : J) (x : J → Y) := update x i y
  let S := univ.filter (fun x => ∀ i, A i x = 1)
  let N := (Fintype.card (J → Y) : ℝ)
  have pn : 0 < N := by unfold N; positivity
  let d (i : J) (x : J → Y) := m i x / N
  let c (i : J) := load π (d i) i
  have hc (i x) : 0 ≤ c i x := load_nonneg (fun z => div_nonneg (e.1 i z) pn.le) i x
  rcases pack_or_cover π S c hc p with ⟨D,k,v⟩|⟨q,hq,out,total,h⟩
  · let B (i : J) (x : J → Y) : ℝ := if π i x ∈ D i then A i x else 0
    refine ⟨B,?_,?_,?_,?_,lt_of_le_of_lt (sum_le_sum ?_) v⟩
    · intro i x z
      simp only [B,π,update_idem,f i x z]
    · intro i x; unfold B; split
      · exact a i x
      exact Or.inl rfl
    · intro i x; unfold B; split
      · exact le_rfl
      rcases a i x with u|u <;> simp [u]
    · intro x u
      obtain ⟨i,r⟩ := k x (mem_filter.mpr ⟨mem_univ _,u⟩)
      exact ⟨i,by simp [B,r,u]⟩
    intro i _
    let g (z) := if z ∈ D i then (1:ℝ) else 0
    have eq : ∑ z ∈ D i, c i z = ∑ x, d i x * g (π i x) := by
      rw [← load_test]
      simp only [g,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,c]
    rw [eq,Fintype.expect_eq_sum_div_card,sum_div]
    refine sum_le_sum fun x _ => ?_
    have le : B i x ≤ g (π i x) := by
      unfold B g
      split
      · rcases a i x with u|u <;> simp [u]
      exact le_rfl
    change m i x * B i x / N ≤ m i x / N * g (π i x)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (e.1 _ _)) pn.le
  · exfalso
    refine t.not_ge (w Y m A (fun x => N * q x) e ⟨f,a,fun x => mul_nonneg pn.le (hq _),?_,?_,?_⟩)
    · rw [Fintype.expect_eq_sum_div_card,← mul_sum,total,mul_one]
      exact div_self pn.ne'
    · intro x ne
      exact (mem_filter.mp (show x ∈ S by
        by_contra no
        simp [out x no] at ne)).2
    intro i g hg ng
    have v := sum_le_sum (s:=univ) (fun z _ => mul_le_mul_of_nonneg_right (h i z) (ng z))
    change ∑ z, load π q i z * g z ≤ ∑ z, M * load π (d i) i z * g z at v
    have eq (x) : g (π i x) = g x := hg x y
    simp only [mul_assoc,← mul_sum,load_test,eq,d,div_mul_eq_mul_div,← sum_div] at v
    simp only [Fintype.expect_eq_sum_div_card,mul_assoc,← mul_sum]
    rw [mul_div_cancel_left₀ _ pn.ne']
    exact v

end SimplexRemoval.Stone
