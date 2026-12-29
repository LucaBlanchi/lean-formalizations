module
public import Proofs.Green
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

@[expose] public section
open Classical Function Set
namespace SpectralRadii.Walk
noncomputable section

variable {G I : Type} [Group G] (S : I → G)

/-- A list of distinct nontrivial involutions generating G. -/
structure Mark : Prop where
  inj : Injective S
  nontriv : ∀ i, S i ≠ 1
  square : ∀ i, S i * S i = 1
  gen : Subgroup.closure (range S) = ⊤

def small (i : I) : Subgroup.closure (range S) := ⟨S i, Subgroup.subset_closure ⟨i,rfl⟩⟩

theorem small_mark (hi : Injective S) (hn : ∀ i, S i ≠ 1) (hs : ∀ i, S i * S i = 1) :
    Mark (small S) := by
  refine ⟨fun _ _ h => hi (congrArg Subtype.val h),fun i h => hn i (congrArg Subtype.val h),
    fun i => Subtype.ext (hs i),?_⟩
  apply top_unique
  intro g _
  let H := Subgroup.closure (range (small S))
  have h : Subgroup.closure (range S) ≤ H.map (Subgroup.closure (range S)).subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨small S i,Subgroup.subset_closure ⟨i,rfl⟩,rfl⟩
  obtain ⟨a,ha,he⟩ := h g.property
  exact (show a = g from Subtype.ext he) ▸ ha

theorem Mark.word {S : I → G} (h : Mark S) (g : G) : ∃ w : List I, (w.map S).prod = g := by
  suffices ∀ x ∈ Subgroup.closure (range S), ∃ w : List I, (w.map S).prod = x from
    this g (by rw [h.gen]; trivial)
  intro x hx
  induction hx using Subgroup.closure_induction with
  | one => exact ⟨[],rfl⟩
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[i],by simp⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a++b,by simp⟩
  | inv _ he hx =>
    clear he
    obtain ⟨a,rfl⟩ := hx
    refine ⟨a.reverse,?_⟩
    induction a with
    | nil => simp
    | cons i l ih => rw [List.reverse_cons,List.map_append,List.prod_append,ih]; simp [show (S i)⁻¹ = S i from inv_eq_of_mul_eq_one_right (h.square i)]

variable [Fintype I]

def adj (f : G → ℝ) (g : G) := ∑ i, f (g * S i)
def mass (x : G) : ℝ := if x = 1 then 1 else 0
def steps (n : ℕ) := (adj S)^[n] (mass (G := G))

@[simp] theorem steps_zero : steps S 0 = mass := rfl
theorem steps_succ (n : ℕ) : steps S (n+1) = adj S (steps S n) :=
  iterate_succ_apply' _ _ _

theorem nn (n : ℕ) (g : G) : 0 ≤ steps S n g := by
  induction n generalizing g with
  | zero => simp [mass]; split <;> norm_num
  | succ n ih =>
    rw [steps_succ,adj]
    exact Finset.sum_nonneg fun i _ => ih _

theorem steps_count (n : ℕ) (g : G) : steps S n g =
    ∑ w : Fin n → I, mass (g * ((List.ofFn w).map S).prod) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [steps_succ,adj,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => I)),Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ,mul_assoc]

theorem steps_bound (n : ℕ) (g : G) : steps S n g ≤ (Fintype.card I : ℝ)^n := by
  rw [steps_count]
  exact le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun w _ => by
    unfold mass; split <;> norm_num) (by simp)

theorem propagate {g : G} (l : List I) (n : ℕ) :
    steps S n (g * (l.map S).prod) ≤ steps S (n + l.length) g := by
  induction l generalizing g with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,List.length_cons,← Nat.add_assoc,steps_succ,adj]
    exact (ih (g := g * S i)).trans (Finset.single_le_sum (f := fun i =>
      steps S (n + l.length) (g * S i)) (fun _ _ => nn _ _ _) (Finset.mem_univ i))

def Super (l : ℝ) : Prop := ∃ f : G → ℝ, (∀ g, 0 < f g) ∧ ∀ g, adj S f g ≤ l * f g

def Bound (l : ℝ) : Prop := 0 ≤ l ∧ ∀ n : ℕ, steps S n 1 ≤ l^n

theorem super_bound {l : ℝ} (h : Super S l) : Bound S l := by
  obtain ⟨f,hp,hf⟩ := h
  have hl : 0 ≤ l := nonneg_of_mul_nonneg_left
    (le_trans (Finset.sum_nonneg (fun _ _ => (hp _).le)) (hf 1)) (hp 1)
  have aux (n : ℕ) (g : G) : steps S n g * f 1 ≤ l^n * f g := by
    induction n generalizing g with
    | zero =>
      rw [steps_zero,mass,pow_zero,one_mul]
      split
      · subst g; simp
      · rw [zero_mul]; exact (hp _).le
    | succ n ih =>
      rw [steps_succ,adj,Finset.sum_mul,pow_succ,mul_assoc]
      refine le_trans (Finset.sum_le_sum (fun i _ => ih (g*S i))) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hf _) (pow_nonneg hl _)
  exact ⟨hl,fun n => le_of_mul_le_mul_right (aux n 1) (hp 1)⟩

end
end SpectralRadii.Walk
