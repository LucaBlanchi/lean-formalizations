module
public import Proofs.Average
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace WordTests
open Function
variable {G Q U : Type} [Group G] [Group Q] [Group U] [Finite G] [Finite Q] [Finite U]
variable {s r : ℕ}

abbrev Words (s r : ℕ) := Fin r → FreeGroup (Fin s)

def prob (G : Type) [Group G] [Finite G] (w : Words s r) :=
  avg (fun x : Fin s → G => δ (lift r (FreeGroup.lift x) w))

def Cancels (f : (Fin r → Q) → ℝ) :=
  ∀ (N : Subgroup Q), N.Normal → N ≠ ⊥ →
    ∀ x, avg (fun y : Fin r → N => f (x * lift r N.subtype y)) = 0

def Visible (r : ℕ) (Q : Type) [Group Q] [Finite Q] :=
  ∃ f : (Fin r → Q) → ℝ, f 1 ≠ 0 ∧ Cancels f

abbrev Epi (G Q : Type) [Group G] [Group Q] :=
  {p : G →* Q // Surjective p}

def epis (G Q : Type) [Group G] [Group Q] : ℕ := Nat.card (Epi G Q)

def power (r : ℕ) (G : Type) : ℝ := (Nat.card G : ℝ)^r

theorem power_pos (r : ℕ) (G : Type) [Finite G] [Nonempty G] : 0 < power r G :=
  pow_pos (by exact_mod_cast Nat.card_pos (α := G)) _

theorem card_power (r : ℕ) (G : Type) [Finite G] :
    (Nat.card (Fin r → G) : ℝ) = power r G := by
  simp [Nat.card_fun,power]

omit [Finite G] [Finite U] in
theorem lift_inj {π : G →* U} (h : Injective π) (r : ℕ) : Injective (lift r π) :=
  fun _ _ e => funext (fun i => h (congrFun e i))

theorem uniform_range (π : U →* G) (f : (Fin r → G) → ℝ) :
    avg (fun w => f (lift r π w)) = avg (fun y => f (lift r π.range.subtype y)) :=
  uniform (lift r π.rangeRestrict) (lift_onto π.rangeRestrict_surjective r)
    (fun y => f (lift r π.range.subtype y))

theorem kernel_measure (π : U →* G) (r : ℕ) :
    avg (fun w => δ (lift r π w)) = 1 / power r π.range := by
  rw [uniform_range π δ]
  have h := lift_inj (show Injective π.range.subtype from Subtype.val_injective) r
  simp only [δ_map h,avg_δ,card_power]

omit [Finite G] [Finite Q] [Finite U] in
theorem lift_ker {π : U →* G} {q : U →* Q} (h : π.ker ≤ q.ker)
    {w} (hw : lift r π w = 1) : lift r q w = 1 := funext fun i =>
  h (show w i ∈ π.ker from congrFun hw i)

omit [Finite G] in
theorem kill_avg {π : U →* G} {q : U →* Q} (hq : Surjective q)
    {f : (Fin r → Q) → ℝ} (hf : Cancels f) (hn : ¬π.ker ≤ q.ker) (x : Fin r → Q) :
    avg (fun y => f (x * lift r (q.comp π.ker.subtype) y)) = 0 := by
  let t := q.comp π.ker.subtype
  have he : t.range = π.ker.map q := by ext a; simp [t,MonoidHom.mem_range,Subgroup.mem_map]
  have norm : t.range.Normal := he.symm ▸ (inferInstance : π.ker.Normal).map q hq
  have nt : t.range ≠ ⊥ := by
    intro ht
    apply hn
    intro a ha
    have hm : t ⟨a,ha⟩ ∈ t.range := ⟨_,rfl⟩
    rw [ht,Subgroup.mem_bot] at hm
    exact hm
  exact (uniform_range t (fun z => f (x*z))).trans (hf _ norm nt x)

theorem test_kernel (π : U →* G) (q : U →* Q) (hq : Surjective q)
    {f : (Fin r → Q) → ℝ} (hf : Cancels f) :
    avg (fun w => δ (lift r π w) * f (lift r q w)) =
      (by classical exact if π.ker ≤ q.ker then f 1 / power r π.range else 0 : ℝ) := by
  classical
  by_cases h : π.ker ≤ q.ker
  · rw [ite_eq_left h,show f 1 / power r π.range = 1 / power r π.range * f 1 by ring,← kernel_measure,← avg_mul]
    apply avg_congr
    intro w
    unfold δ
    split
    · rename_i e; rw [lift_ker h e]
    · simp
  rw [ite_eq_right h]
  let g (w : Fin r → U) := δ (lift r π w) * f (lift r q w)
  have he (y : Fin r → π.ker) : avg (fun w => g (w * lift r π.ker.subtype y)) = avg g :=
    right _ _
  have hz (w : Fin r → U) : avg (fun y => g (w * lift r π.ker.subtype y)) = 0 := by
    have e (y : Fin r → π.ker) : lift r π (lift r π.ker.subtype y) = 1 :=
      funext (fun i => (y i).property)
    simp only [g,map_mul,e,mul_one,mul_avg]
    rw [show (fun y => f (lift r q w * lift r q (lift r π.ker.subtype y))) =
      (fun y => f (lift r q w * lift r (q.comp π.ker.subtype) y)) from rfl,
      kill_avg hq hf h,mul_zero]
  simpa only [he,hz,avg_const] using avg_comm (fun y w => g (w * lift r π.ker.subtype y))

end WordTests
