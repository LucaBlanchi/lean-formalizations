module

public import Proofs.BiasTrace
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ}

abbrev Pattern (j : ℕ) := Setoid (Fin j)

instance patterns (j : ℕ) : Fintype (Pattern j) := by
  letI : Finite (Pattern j) := Finite.of_injective (fun r : Pattern j => r.r)
    (fun r s h => Setoid.ext fun i k => Iff.of_eq (congrFun (congrFun h i) k))
  exact Fintype.ofFinite _

def degree (f : Fin j → V) (x : V) := (univ.filter fun i => f i = x).card

omit [Fintype V] in
theorem degree_pos {f : Fin j → V} (hf : Surjective f) (x : V) : 0 < degree f x := by
  obtain ⟨i,hi⟩ := hf x
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem degree_sum (f : Fin j → V) : ∑ x, degree f x = j := by
  simpa [degree] using sum_fiberwise (univ : Finset (Fin j)) f (fun _ => (1:ℕ))

omit [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] in
theorem ker_iff {f : Fin j → V} {w : Fin j → ι} (h : Setoid.ker w = Setoid.ker f)
    (x y : Fin j) : w x = w y ↔ f x = f y := by
  change (Setoid.ker w).r x y ↔ (Setoid.ker f).r x y
  rw [h]

omit [DecidableEq ι] [DecidableEq V] in
theorem fiber_sum {f : Fin j → V} (hf : Surjective f) (g : (Fin j → ι) → ℂ) :
    (∑ w : Fin j → ι with Setoid.ker w = Setoid.ker f, g w) =
      ∑ e : V ↪ ι, g (e ∘ f) := by
  symm
  refine sum_bij (fun (e : V ↪ ι) _ => e ∘ f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e _
    exact mem_filter.mpr ⟨mem_univ _,Setoid.ext fun _ _ => e.injective.eq_iff⟩
  · intro e _ e' _ he
    ext x;obtain ⟨i,rfl⟩ := hf x
    exact congrFun he i
  intro w hw
  have hh := ker_iff (mem_filter.mp hw).2
  choose v hv using hf
  let e : V ↪ ι := ⟨fun x => w (v x),fun x y h => by
    simpa only [hv] using (hh (v x) (v y)).mp h⟩
  exact ⟨e,mem_univ _,funext fun i => (hh _ _).mpr (hv _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem regroup (p : ℝ) (b : Bits ι) (f : Fin j → V) (e : V ↪ ι) :
    (∏ x, bit p (b (e (f x)))) = ∏ i, bit p (b (e i)) ^ degree f i := by
  rw [←prod_fiberwise univ f]
  refine prod_congr rfl fun i _ => ?_
  rw [degree,←prod_const]
  exact prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

variable [NeZero j]

def phaseSum (Q : Mat ι) (f : Fin j → V) :=
  ∑ e : V ↪ ι, edges Q (e ∘ f)

def piece (u : Scenario a) (r : Pattern j) :=
  (u.ψ/u.L)^j * ∑ w : Fin j → u.I with Setoid.ker w = r,
    edges u.Q w * avg u.m u.p (fun b => ∏ i, bit u.p (b (w i)))

theorem observed_sum (u : Scenario a) (j : ℕ) [NeZero j] :
    observed u.m u.A u.p u.t j = ∑ r : Pattern j, piece u r := by
  rw [observed,ite_eq_right (NeZero.ne j)]
  simp_rw [masked_words,avg_sum,avg_mul]
  unfold piece
  rw [←Finset.mul_sum,←u.scalar,mul_pow]
  simp_rw [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Scenario.A,u.frame.off_eq,edges_scale]
  change _ = _ * (edges (phase u.γ u.P) w * _)
  unfold Scenario.n
  ring

theorem piece_factor (u : Scenario a) {f : Fin j → V} (hf : Surjective f) :
    piece u (Setoid.ker f) = (u.ψ/u.L)^j * phaseSum u.Q f *
      ∑ S, productWeight u.p (degree f) S * moment u.m u.n u.p S.card := by
  rw [piece,fiber_sum hf,phaseSum,mul_assoc,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp_rw [Function.comp_apply,regroup,bit_product u.law u.box.q.le]
  rfl


end Bias

end ManovaMoments
