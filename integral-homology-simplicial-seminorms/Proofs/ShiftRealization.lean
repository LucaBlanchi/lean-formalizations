module

public import Proofs.ShiftRows

@[expose] public section

namespace ZeroSeminorm.Polar

open Words Encoding Filter Topology

variable {A : Type*} [AddCommGroup A] (N : AddGroupSeminorm A) (g : ℕ → A)
  (b : Form → ℕ → Fraction) (r : Form → ℕ → Bool)

def limits : Prop := ∀ v, Antitone (amount ∘ b v) ∧
  Tendsto (amount ∘ b v) atTop (𝓝 (N (evaluate g v)))

def polar := {y : ℕ → ℝ | ∀ v, |evaluate y v| ≤ N (evaluate g v)}

theorem exact_polar (hb : limits N g b)
    (hr : ∀ v t, r v t = true → N (evaluate g v) = 0) :
    encoded (arrange b r) = polar N g := by
  rw [(encoding _).2.2.2]
  ext y
  have E (j : ℕ) : eval (arrange b r).u j y = evaluate y (row j) := shifted j y
  constructor
  · intro h v
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (hb v).2 ?_
    intro k
    obtain ⟨j,hj,hk⟩ := delayed v k
    have H := (h j).2.2
    rw [E j] at H
    simp only [arrange,hj,hk] at H
    rw [Function.comp_apply,amount,le_div_iff₀ (by positivity),mul_comm]
    exact H
  · intro h j
    have B (v : Form) (k : ℕ) : |evaluate y v| ≤ amount (b v k) :=
      (h v).trans ((hb v).1.le_of_tendsto (hb v).2 k)
    refine ⟨?_,?_,?_⟩
    · have h₀ : |y j| ≤ amount (b ([j],[]) 0) := by simpa [evaluate] using B ([j],[]) 0
      apply h₀.trans
      simp only [amount,arrange,Nat.cast_succ]
      exact (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg (α:=ℝ)
        (b ([j],[]) 0).2)])).trans (le_add_of_nonneg_right zero_le_one)
    · by_cases T : r (row j) (tick j) = true
      · have hv := h (row j)
        rw [hr _ _ T] at hv
        have h₁ := shifted j y
        rw [abs_nonpos_iff.mp hv] at h₁
        simpa [arrange,eval,T] using h₁
      · simp [arrange,eval,T]
    · rw [E j,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (B (row j) (tick j))

theorem gauge (hom : ∀ (k : ℤ) a, N (k • a) = |(k:ℝ)| * N a)
    (hb : limits N g b) (hr : ∀ v t, r v t = true → N (evaluate g v) = 0)
    (v : Form) :
    IsGreatest ((fun y => evaluate y v) '' encoded (arrange b r)) (N (evaluate g v)) := by
  rw [exact_polar N g b r hb hr]
  obtain ⟨f,hf,he⟩ := support N hom (evaluate g v)
  have E (w : Form) : evaluate (f ∘ g) w = f (evaluate g w) := by
    have H (l : List ℕ) : (l.map (f ∘ g)).sum = f (l.map g).sum := by
      induction l <;> simp_all
    rw [evaluate,H,H,← map_sub];rfl
  refine ⟨⟨f ∘ g,fun w => ?_,(E v).trans he⟩,?_⟩
  · rw [E];exact hf _
  · rintro _ ⟨y,hy,rfl⟩
    exact (le_abs_self _).trans (hy v)

theorem jump (v : Form) (t : ℕ) (h : r v t = true) :
    ∃ j, ∀ x ∈ space (arrange b r), ∀ s,
      height x (s+1) j - height x s j = evaluate (primary x s) v := by
  obtain ⟨j,hj,hk⟩ := delayed v t
  refine ⟨j,fun x hx s => ?_⟩
  rw [(hx.1 s j).2.2,← weight_eval v j hj]
  simp [dot,arrange,hj,hk,h]

end ZeroSeminorm.Polar
