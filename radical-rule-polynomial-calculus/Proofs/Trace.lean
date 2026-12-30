module
public import Proofs.Static

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {P Q : MvPolynomial σ K} {L : List (MvPolynomial σ K)} {n D : ℕ}

/-- Record the actual number of applications of the radical inference. -/
inductive Trace (F : Set (MvPolynomial σ K)) : List (MvPolynomial σ K) → ℕ → Prop where
  | nil : Trace F [] 0
  | pc {Q L r} : Step F false L Q → Trace F L r → Trace F (Q :: L) r
  | root {Q : MvPolynomial σ K} {L r} : Q^2 ∈ L → Trace F L r → Trace F (Q :: L) (r+1)

theorem ordinary (h : Trace F L n) (hn : n = 0) : Valid F false L := by
  induction h with
  | nil => exact .nil
  | pc e _ ih => exact .cons e (ih hn)
  | root => contradiction

theorem step_mono {G : Set (MvPolynomial σ K)} (h : Step F false L Q)
    (hfg : F ⊆ G) : Step G false L Q := by
  cases h with
  | input e => exact .input (hfg e)
  | zero => exact .zero
  | linear e => exact .linear e
  | var i e => exact .var i e
  | root e => contradiction

theorem trace_mono {G : Set (MvPolynomial σ K)} (h : Trace F L n)
    (hfg : F ⊆ G) : Trace G L n := by
  induction h with
  | nil => exact .nil
  | pc e _ ih => exact .pc (step_mono e hfg) ih
  | root e _ ih => exact .root e ih

theorem cost_mem (h : Q ∈ L) : Q.support.card ≤ cost L := by
  induction L with
  | nil => simp at h
  | cons P L ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    · exact (ih e).trans (Nat.le_add_left _ _)

theorem first_root {r : ℕ} (h : Trace F L n) (hn : n = r+1) :
    ∃ P ∈ L, Trace (insert P F) L r ∧
      ∃ U, Valid F false U ∧ P ^ 2 ∈ U ∧ cost U ≤ cost L := by
  induction h generalizing r with
  | nil => contradiction
  | pc e _ ih =>
    obtain ⟨P,hP,h',U,hU,h2,hc⟩ := ih hn
    exact ⟨P,List.mem_cons_of_mem _ hP,.pc (step_mono e (Set.subset_insert _ _)) h',
      U,hU,h2,hc.trans (by rw [cost_cons]; omega)⟩
  | @root Q L j e hj ih =>
    cases j with
    | zero =>
      have hr : r = 0 := by omega
      subst r
      exact ⟨Q,List.mem_cons_self,.pc (.input (Set.mem_insert _ _))
        (trace_mono hj (Set.subset_insert _ _)),L,ordinary hj rfl,e,by rw [cost_cons]; omega⟩
    | succ j =>
      have hr : r = j+1 := by omega
      subst r
      obtain ⟨P,hP,h',U,hU,h2,hc⟩ := ih (r := j) rfl
      exact ⟨P,List.mem_cons_of_mem _ hP,.root e h',U,hU,h2,hc.trans (by rw [cost_cons]; omega)⟩

theorem trace_degree (h : Trace F L n) (hf : ∀ P ∈ F, P.totalDegree ≤ D) :
    ∀ P ∈ L, P.totalDegree ≤ D + cost L := by
  induction h with
  | nil => simp
  | @pc Q L r e _ ih =>
    intro A hA
    rw [cost_cons]
    rcases List.mem_cons.mp hA with rfl|hA
    · clear hA
      cases e with
      | input f => exact (hf _ f).trans (by omega)
      | zero => simp
      | linear u =>
        suffices A.totalDegree ≤ D + cost L by omega
        induction u using Submodule.span_induction with
        | mem P hP => exact ih _ hP
        | zero => simp
        | add _ _ _ _ v w => exact (totalDegree_add ..).trans (max_le v w)
        | smul a _ _ v => exact (totalDegree_smul_le ..).trans v
      | @var P i hP =>
        by_cases hz : P = 0
        · simp [hz]
        have hc : 0 < P.support.card :=
          card_pos.mpr (nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hz))
        have hd := ih P hP
        rw [support_mul_X,card_map]
        apply (totalDegree_mul ..).trans
        rw [totalDegree_X]; omega
      | root hr => contradiction
    · exact (ih A hA).trans (by omega)
  | @root Q L j e _ ih =>
    intro A hA
    rw [cost_cons]
    rcases List.mem_cons.mp hA with rfl|hA
    · have hq := ih _ e; rw [deg_square] at hq; omega
    · exact (ih A hA).trans (by omega)

end RadicalPC.Size
