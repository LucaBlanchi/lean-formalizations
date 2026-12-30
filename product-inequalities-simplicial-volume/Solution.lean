module

public import Proofs

@[expose] public section

namespace ProductVolume
noncomputable section
open Equiv Finset Singular
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
  {r : V} {f g : Perm V → ℝ}

/-- The parity-sensitive squared bound for one alternating cup product. -/
theorem euclidean_bound (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    (weight p : ℝ) * weight q * cup f g ^ 2 ≤ Fintype.card V := by
  exact euclidean p q hp hq hs ht hr hf hg

/-- The two uniform local constants. -/
theorem simplex_bound (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hs : S.card = p + 1) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    |cup f g| ≤ if p = 2 ∧ q = 2 then 2 / 3 else 3 / 5 := by
  exact local_bound p q hp hq hs ht hr hf hg

/-- The sharp estimate with a factor of degree two. -/
theorem tournament_bound (q : ℕ) (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S)
    (hf : Face S f) (hg : Face (insert r Sᶜ) g) :
    2 * (q + ↑(q % 2) + 1 : ℝ) * |cup f g| ≤ (q + ↑(q % 2) + 2 : ℝ) := by
  exact tournament q hS ht hr hf hg

/-- An extremal pair of cocycles exists for every grid of slots. -/
theorem tournament_attainment {N : ℕ} {r : Fin N} (q : ℕ) {S : Finset (Fin N)} (hS : S.card = 3) (ht : Sᶜ.card = q) (hr : r ∈ S) :
    ∃ f g : Perm (Fin N) → ℝ, Face S f ∧ Face (insert r Sᶜ) g ∧
      2 * (q + ↑(q % 2) + 1 : ℝ) * cup f g = (q + ↑(q % 2) + 2 : ℝ) := by
  exact Round.attain q hS ht hr

variable {K L : Family} {p q : ℕ}

/-- Proposition 4.1 on bounded cohomology, with the quotient seminorm expressed on representatives. -/
theorem square_bound (f : Co K 3) (hf : Closed f) (b : bounded f) :
    Closed (internal f f) ∧ bounded (internal f f) ∧
    (∀ g : Co K 3, bounded g → sameClass g f → sameClass (internal g g) (internal f f)) ∧
    classNorm (internal f f) ≤ 5/12*(classNorm f)^2 := by
  exact ⟨internal_closed hf hf,bounded_internal b b,fun _ bg h => h.square (h.closed hf) hf bg b,
    square_estimate hf b⟩

/-- The 5/12 bound for the alternating square of each bounded cocycle on every simplex. -/
theorem square_local (f : Co K 3) (hf : Closed f) (b : BoundedBy f 1) :
    BoundedBy (alternating (internal (alternating f) (alternating f))) (5/12) := by
  intro z
  rw [internal_alt]
  exact square_point hf b z

/-- Sharpness for a four-simplex, without any assertion of global sharpness. -/
theorem square_example : ∃ f : Co (standard (Fin 5)) 3, Closed f ∧ BoundedBy f 1 ∧
      alternating (internal (alternating f) (alternating f)) (Chain.basis (id : Fin 5 → Fin 5)) = 5/12 := by
  exact Example.witness

/-- Proposition 4.2 on the unreduced bounded cohomology of arbitrary simplex families. -/
theorem many_cups (k : ℕ) (f : ℕ → Co K 3) (h : ∀ i < k, Closed (f i)) (b : ∀ i < k, bounded (f i)) :
    Closed (cups f k) ∧ bounded (cups f k) ∧
    (∀ g : ℕ → Co K 3, (∀ i < k, bounded (g i)) → (∀ i < k, sameClass (g i) (f i)) →
      sameClass (cups g k) (cups f k)) ∧
    classNorm (cups f k) ≤ √(squareConstant k) * ∏ i ∈ range k, classNorm (f i) := by
  exact ⟨cups_closed h,cups_bounded b,fun _ bg e => cups_eq h b e bg,cups_bound h b⟩

/-- Corollary of Proposition 4.2 for iterated products of two-cycles in arbitrary spaces. -/
theorem many_products (k : ℕ) (X : Type*) [TopologicalSpace X]
    (a : C (singular X) (2*k+1)) (v : ℝ) (h : ChainSeries k X a v) :
    bd (singular X) (2*k) a = 0 ∧ v ≤ √(squareConstant k) * volume (singular X) (2*k+1) a := by
  exact many_lower h

/-- Bound on the averaged cup on arbitrary simplex families. -/
theorem cup_bound (hp : 2 ≤ p) (hq : 2 ≤ q)
    (f : Co K (p+1)) (g : Co L (q+1)) (hf : Closed f) (hg : Closed g)
    (bf : BoundedBy f 1) (bg : BoundedBy g 1) :
    BoundedBy (alternating (AW (alternating f) (alternating g)))
      (if p = 2 ∧ q = 2 then 2 / 3 else 3 / 5) := by
  exact AW_bound hp hq f g hf hg bf bg

/-- Alexander–Whitney against the signed shuffle with alternating first input. -/
theorem cross_pairing (f : Co K (p+1)) (g : Co L (q+1)) (x : C K (p+1)) (y : C L (q+1)) :
    AW (alternating f) g (cross K L p q x y) = alternating f x * g y := by
  exact AW_cross f g x y

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A positive-degree-one class has zero seminorm. -/
theorem one_vanishes (x : C (singular X) 2) (hx : bd (singular X) 1 x = 0) :
    volume (singular X) 2 x = 0 := by
  exact degree_one x hx

/-- The shuffle of two cycles is a cycle in positive total degree. -/
theorem shuffle_closed (h : 0 < p+q) (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    bd (singular (X × Y)) (p+q) (shuffle x y) = 0 := by
  exact shuffle_cycle h x y hx hy

/-- The lower bounds for real singular cycles in every positive bidegree. -/
theorem lower_cycles (hp : 0 < p) (hq : 0 < q)
    (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
    (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0) :
    (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * volume (singular X) (p+1) x *
      volume (singular Y) (q+1) y ≤ volume (singular (X × Y)) (p+q+1) (shuffle x y) := by
  exact lower hp hq x y hx hy

/-- The homological product is well-defined and has the asserted seminorm bounds. -/
theorem lower_homology (hp : 0 < p) (hq : 0 < q) (a : Hom X p) (b : Hom Y q) :
    ∃ c : Hom (X × Y) (p+q),
      (∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
        (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0),
        cl x hx = a → cl y hy = b →
          (LinearMap.range (bd (singular (X × Y)) (p+q+1))).mkQ (shuffle x y) = c.val) ∧
      (if p = 2 ∧ q = 2 then 3 / 2 else 5 / 3) * ‖a‖ * ‖b‖ ≤ ‖c‖ := by
  have h : 0 < p + q := by omega
  refine ⟨times h a b, ?_, Singular.main hp hq a b⟩
  rintro x y hx hy rfl rfl
  exact congrArg Subtype.val (times_cl h x y hx hy).symm

/-- An isometric skew lift of any real singular chain with vanishing zeroth face. -/
theorem gluing {n : ℕ} (x : C (singular X) (n+2))
    (hx : rest (singular X) (0 : Fin (n+2)).succAbove x = 0) :
    ∃ z : C (singular X) (n+3),
      rest (singular X) (0 : Fin (n+3)).succAbove z = x ∧
      rest (singular X) (Equiv.swap 0 1) z = -z ∧ ‖z‖ = ‖x‖ := by
  exact skew_lift x hx

/-- Theorem 1.2 with stronger savings for first degree two and three. -/
theorem upper_homology (hp : 2 ≤ p) (h4 : p ≤ 4) (hq : p ≤ q) (ne : p ≠ 4 ∨ q ≠ 4)
    (a : Hom X p) (b : Hom Y q) :
    ∃ c : Hom (X × Y) (p+q),
      (∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1))
        (hx : bd (singular X) p x = 0) (hy : bd (singular Y) q y = 0),
        cl x hx = a → cl y hy = b →
          (LinearMap.range (bd (singular (X × Y)) (p+q+1))).mkQ (shuffle x y) = c.val) ∧
      ‖c‖ ≤ (((p+q).choose p : ℝ) - (if p = 2 then 3/2 else if p = 3 then 1 else 1/48))
        * ‖a‖ * ‖b‖ := by
  have h : 0 < p + q := by omega
  refine ⟨times h a b, ?_, improved hp h4 hq ne a b⟩
  rintro x y hx hy rfl rfl
  exact congrArg Subtype.val (times_cl h x y hx hy).symm

end
end ProductVolume

namespace ProductVolume.Singular.Paired
open Chain
open scoped Classical
noncomputable section

variable {K : Family} {n m : ℕ}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

theorem cycle_of_pairing {x : C K (n+1)} (hg : glued K n m x) : bd K n x = 0 := by
  exact glued_closed hg

theorem exact_decomposition (x : C K (n+1)) (h : bd K n x = 0) :
    ∃ l : List (ℝ × ℕ × C K (n+1)),
      (∀ t ∈ l, 0 < t.1 ∧ glued K n t.2.1 t.2.2) ∧
      (l.map (fun t => t.1 • t.2.2)).sum = x ∧
      (l.map (fun t => t.1 * (t.2.1:ℝ))).sum = ‖x‖ := by
  exact pieces x h

theorem test_criterion {D : ℝ} (hd : 0 ≤ D) (h : 0 < p+q) :
    tests X Y p q D ↔
    ∀ (x : C (singular X) (p+1)) (y : C (singular Y) (q+1)),
      bd (singular X) p x = 0 → bd (singular Y) q y = 0 →
      volume (singular (X × Y)) (p+q+1) (shuffle x y) ≤
        D * volume (singular X) (p+1) x * volume (singular Y) (q+1) y := by
  exact criterion hd h

theorem surface_reduction :
    tests X Y 2 2 (3/2) ↔
    ∀ (x : C (singular X) 3) (y : C (singular Y) 3),
      bd (singular X) 2 x = 0 → bd (singular Y) 2 y = 0 →
      volume (singular (X × Y)) 5 (shuffle x y) =
        3/2 * volume (singular X) 3 x * volume (singular Y) 3 y := by
  rw [criterion (by norm_num) (by decide)]
  constructor
  · intro ht x y hx hy
    refine le_antisymm (ht x y hx hy) ?_
    simpa using lower (by decide : 0 < 2) (by decide : 0 < 2) x y hx hy
  · exact fun ht x y hx hy => (ht x y hx hy).le

end
end ProductVolume.Singular.Paired
