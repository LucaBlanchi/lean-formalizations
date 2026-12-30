module

public import Proofs.Geo.Monotone

/-! A common increasing sequence of precisions for both volume functions. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

def ceilingCost (p b k : ℕ) := ⌈constant k * (b * Real.logb 2 p) ^ k⌉₊

lemma sv_bound (p k : ℕ) [Fact p.Prime] (ha : 0 < a) (hb : 0 < b) :
    sv (ZMod (p^b)) (p^a) k ≤ ceilingCost p b k := by
  have t := (sv_upper p a b k ha hb)
  have f : (0:ℝ) ≤ Real.logb 2 p := zero_le_one.trans (log_prime p)
  have g : (↑(min a b : ℕ) : ℝ) ≤ b := by exact_mod_cast min_le_right a b
  have j : 0 ≤ constant k := by unfold constant; positivity
  have u := t.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right g f) k) j).trans (Nat.le_ceil _))
  exact_mod_cast u

lemma sv_mono {d : ℕ} (p r k : ℕ) [Fact p.Prime] [NeZero r] (e : b ≤ d) :
    sv (ZMod (p^b)) r k ≤ sv (ZMod (p^d)) r k := by
  obtain ⟨z,g,q⟩ := sv_min (ZMod (p^d)) r k
  exact (sv_le (coeff_basis (reduceAt p e) g)).trans
    ((card_le_card (coeff_support _ z)).trans_eq q)

lemma next_level (p k : ℕ) [Fact p.Prime] (hb : 0 < b) :
    ∃ d : ℕ, b < d ∧ ∀ a : ℕ, d ≤ a →
      sv (ZMod (p^b)) (p^a) (k+1) < sv (ZMod (p^d)) (p^a) (k+1) ∧
      quotientVolume p b (p^a) (k+1) < quotientVolume p d (p^a) (k+1) := by
  obtain ⟨n,h⟩ := sv_unbounded p k (↑(p^(b-1)*ceilingCost p b (k+1) : ℕ))
  let d := max (b+1) (n+1)
  have e : b < d := le_max_left (b+1) (n+1)
  have q : n+1 ≤ d := le_max_right _ _
  refine ⟨d,e,fun a u => ?_⟩
  have f : p^(b-1)*ceilingCost p b (k+1) < sv (ZMod (p^(n+1))) (p^a) (k+1) := by
    exact_mod_cast h a (q.trans u)
  have v := (Nat.mul_le_mul_left (p^(b-1)) (sv_bound p (k+1) (by omega : 0 < a) hb)).trans_lt
    (f.trans_le (sv_mono p _ _ q))
  exact ⟨(Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _)).trans_lt v,
    rate_strict hb e.le v⟩

lemma levels (p k : ℕ) [Fact p.Prime] :
    ∃ f : ℕ → ℕ, f 0 = 1 ∧ StrictMono f ∧ ∀ n a : ℕ, f n ≤ a →
      StrictMonoOn (fun i => sv (ZMod (p^(f i))) (p^a) (k+1)) (Set.Iic n) ∧
      StrictMonoOn (fun i => quotientVolume p (f i) (p^a) (k+1)) (Set.Iic n) := by
  choose g h using fun x : {b : ℕ // 0 < b} => next_level p k x.property
  let f : ℕ → {b : ℕ // 0 < b} := Nat.rec ⟨1,by decide⟩
    (fun _ x => ⟨g x,x.property.trans (h x).1⟩)
  have t : StrictMono (fun i => (f i).val) := strictMono_nat_of_lt_succ fun i => (h (f i)).1
  refine ⟨_,rfl,t,fun n a hn => ?_⟩
  have u (i j : ℕ) (e : i < j) (q : j ≤ n) :
      sv (ZMod (p^(f i).val)) (p^a) (k+1) < sv (ZMod (p^(f j).val)) (p^a) (k+1) ∧
      quotientVolume p (f i).val (p^a) (k+1) < quotientVolume p (f j).val (p^a) (k+1) := by
    induction j, e using Nat.le_induction with
    | base => exact (h (f i)).2 a ((t.monotone q).trans hn)
    | succ j _ ih =>
      have x := ih (by omega)
      have y := (h (f j)).2 a ((t.monotone q).trans hn)
      exact ⟨x.1.trans y.1,x.2.trans y.2⟩
  exact ⟨fun _ _ _ q e => (u _ _ e q).1,fun _ _ _ q e => (u _ _ e q).2⟩

end CyclicBar.Geo
