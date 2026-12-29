module
public import Proofs.Range
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Finset Filter Classical
variable {G H : Type} [Group G] [Group H]

inductive Path (S : Finset G) : ℕ → G → Prop
  | nil : Path S 0 1
  | step {n g s} : s ∈ S → Path S n g → Path S (n+1) (s*g)

def length (S : Finset G) (g : G) : ℕ := sInf {n | Path S n g}

def mean (S : Finset G) : ℕ → (G → ℝ) → ℝ
  | 0, f => f 1
  | n+1, f => mean S n fun g => (∑ s ∈ S, f (s*g)) / S.card

def HasSpeed (S : Finset G) (v : ℝ) :=
  Tendsto (fun n : ℕ => mean S n (fun g => length S g) / n) atTop (nhds v)

variable {S : Finset G} {T : Finset H} {g : G} {h : H} {n : ℕ}

theorem Path.upper (p : Path S n g) : length S g ≤ n :=
  Nat.sInf_le (s := {k | Path S k g}) p

theorem Path.minimal (p : Path S n g) : Path S (length S g) g :=
  Nat.sInf_mem (s := {k | Path S k g}) ⟨n,p⟩

theorem Path.pad (p : Path S n g) {a : G} (ha : a ∈ S) (hi : a⁻¹ ∈ S) (k : ℕ) :
    Path S (n+2*k) g := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [show n + 2*(k+1) = n+2*k+1+1 by omega]
    simpa using Path.step hi (Path.step ha ih)

theorem Path.hold (p : Path T n h) (e : 1 ∈ T) {m : ℕ} (hm : n ≤ m) :
    Path T m h := by
  induction hm with
  | refl => exact p
  | step _ ih => simpa using Path.step e ih

theorem Path.pair (p : Path S n g) (q : Path T n h) : Path (S ×ˢ T) n (g,h) := by
  induction p generalizing h with
  | nil => cases q; exact .nil
  |  @step n g s m _ ih =>
    cases q with
    | @step _ _ t j k => exact Path.step (s := (s,t)) (mem_product.mpr ⟨m,j⟩) (ih k)

theorem Path.map (p : Path S n g) (π : G →* H) (sub : ∀ s ∈ S, π s ∈ T) : Path T n (π g) := by
  induction p with
  | nil => rw [map_one]; exact .nil
  | step m _ ih => rw [map_mul]; exact .step (sub _ m) ih

theorem Path.mem (p : Path S n g) : g ∈ Subgroup.closure (S : Set G) := by
  induction p with
  | nil => exact Subgroup.one_mem _
  | step m _ ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure m) ih

theorem mean_mono (S : Finset G) (n : ℕ) {f k : G → ℝ} (h : ∀ g, f g ≤ k g) :
    mean S n f ≤ mean S n k := by
  induction n generalizing f k with
  | zero => exact h _
  | succ n ih =>
    rw [mean,mean]
    exact ih fun g => div_le_div_of_nonneg_right (sum_le_sum fun s _ => h _) (by positivity)

theorem mean_affine (S : Finset G) (hs : S.Nonempty) (n : ℕ) (f : G → ℝ) (a b : ℝ) :
    mean S n (fun g => a*f g + b) = a*mean S n f + b := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [mean,mean,← ih]
    congr 1; funext g
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    have := card_pos.mpr hs
    field_simp

theorem mean_add (S : Finset G) (n : ℕ) (f k : G → ℝ) :
    mean S n (fun g => f g + k g) = mean S n f + mean S n k := by
  induction n generalizing f k with
  | zero => rfl
  | succ n ih =>
    rw [mean,mean,mean,← ih]
    congr 1; funext g
    simp [sum_add_distrib,add_div]

theorem mean_map (π : G →* H) (inj : Set.InjOn π S) (n : ℕ) (f : H → ℝ) :
    mean (S.image π) n f = mean S n (fun g => f (π g)) := by
  induction n generalizing f with
  | zero => simp [mean]
  | succ n ih =>
    rw [mean,mean,ih]
    simp only [sum_image inj,card_image_of_injOn inj,map_mul]
end Cheeger.Speed
