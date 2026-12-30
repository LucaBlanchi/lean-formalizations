module

public import Proofs.Gaps

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street Filter


/-- Abstract interval criterion for countably many switches split
into finite levels. The effect of one switch is eventually smaller
than the effect of the following level. -/
structure Program (C : Type) where
  velocity : Rules C → ℝ
  upper : ℕ → ℝ
  lower : ℕ → ℝ
  price : ℝ
  anti : ∀ {R T}, R ⊆ T → velocity T ≤ velocity R
  change : ∀ R (w : List C), velocity R - velocity (insert w R) ≤ upper w.length
  whole : ∀ {R T}, R ⊆ T → ∀ {n : ℕ}, 0 < n →
    (∀ w : List C, w.length = n → w ∉ R) →
    (∀ w : List C, w.length = n → w ∈ T) → lower n ≤ velocity R - velocity T
  tail : ∀ {R T} (n : ℕ), (∀ w ∈ T, w ∉ R → n ≤ w.length) →
    velocity R - velocity T ≤ price*(1/2)^n
  pos : ∀ n : ℕ, 0 < lower n
  smaller : ∃ n : ℕ, 0 < n ∧ ∀ k ≥ n, upper k < lower (k+1)

namespace Program
variable {C : Type} [Fintype C] [DecidableEq C] (P : Program C)

def layer (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) := (univ : Finset (Fin n → C)).image List.ofFn
lemma layer_iff {n : ℕ} {u : List C} : u ∈ layer C n ↔ u.length = n := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    exact List.length_ofFn
  intro e
  subst n
  exact mem_image.mpr ⟨u.get,mem_univ _,List.ofFn_get _⟩

def flood (R : Rules C) (n : ℕ) : Rules C := {w | w ∈ R ∨ n ≤ w.length}

structure Bracket (x : ℝ) (n : ℕ) (R : Rules C) : Prop where
  short : ∀ w ∈ R, w.length < n
  lo : P.velocity (flood R n) ≤ x
  hi : x ≤ P.velocity R

lemma next {x : ℝ} {n : ℕ} {R : Rules C} (p : P.Bracket x n R)
    (small : P.upper n < P.lower (n+1)) :
    ∃ T : Rules C, P.Bracket x (n+1) T ∧ R ⊆ T ∧ flood T (n+1) ⊆ flood R n := by
  let choices := (layer C n).powerset.filter fun S : Finset (List C) => x ≤ P.velocity (R ∪ (S : Rules C))
  have ok : ∅ ∈ choices := by simpa [choices] using p.hi
  obtain ⟨S,hS,maxS⟩ := exists_max_image choices Finset.card ⟨_,ok⟩
  let T := R ∪ (S : Rules C)
  have short (w) (h : w ∈ T) : w.length < n+1 := by
    rcases h with r|s
    · exact Nat.lt_succ_of_lt (p.short _ r)
    exact Nat.lt_succ_iff.mpr (layer_iff.mp (mem_powerset.mp (mem_filter.mp hS).1 s)).le
  have sub : flood T (n+1) ⊆ flood R n := by
    intro w h
    rcases h with (r|s)|l
    · exact .inl r
    · exact .inr (layer_iff.mp (mem_powerset.mp (mem_filter.mp hS).1 s)).ge
    exact .inr (Nat.le_of_succ_le l)
  refine ⟨T,⟨short,?_,(mem_filter.mp hS).2⟩,Set.subset_union_left,sub⟩
  by_cases full : layer C n ⊆ S
  · refine (P.anti ?_).trans p.lo
    intro w h
    rcases h with r|l
    · exact .inl (.inl r)
    rcases l.eq_or_lt with e|e
    · exact .inl (.inr (full (layer_iff.mpr e.symm)))
    exact .inr e
  obtain ⟨w,hw,missing⟩ := not_subset.mp full
  have q : P.velocity (insert w T) < x := by
    by_contra! h
    have mem : insert w S ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw
        (mem_powerset.mp (mem_filter.mp hS).1)),?_⟩
      simpa only [T,coe_insert,Set.union_insert] using h
    have := maxS _ mem
    rw [card_insert_of_notMem missing] at this
    omega
  have a := P.change T w
  rw [layer_iff.mp hw] at a
  have b := P.whole (R := T) (T := flood T (n+1)) (fun _ h => .inl h) (Nat.succ_pos n)
    (fun z hz h => (short z h).ne hz) (fun _ e => .inr e.ge)
  rw [Nat.succ_eq_add_one] at b
  linarith

theorem interpolate {n : ℕ} (h : ∀ k ≥ n, P.upper k < P.lower (k+1))
    {x : ℝ} (p : P.Bracket x n ∅) : ∃ R, P.velocity R = x := by
  let A (i : ℕ) := {R : Rules C // P.Bracket x (i+n) R}
  have step (i : ℕ) (r : A i) :
      ∃ s : A (i+1), r.val ⊆ s.val ∧ flood s.val (i+1+n) ⊆ flood r.val (i+n) := by
    obtain ⟨s,a,b,c⟩ := P.next r.property (h _ (Nat.le_add_left ..))
    rw [show i+n+1 = i+1+n by omega] at a c
    exact ⟨⟨s,a⟩,b,c⟩
  let seq : ∀ i, A i := Nat.rec (motive := A) ⟨∅,by simpa using p⟩
    (fun i r => (step i r).choose)
  let a (i) := (seq i).val
  let d (i) := flood (a i) (i+n)
  have ma : Monotone a := monotone_nat_of_le_succ (fun i => (step i (seq i)).choose_spec.1)
  have md : Antitone d := antitone_nat_of_succ_le (fun i => (step i (seq i)).choose_spec.2)
  have sub (i : ℕ) : a i ⊆ d i := fun _ h => .inl h
  let R := ⋃ i, a i
  have top (i : ℕ) : R ⊆ d i := by
    apply Set.iUnion_subset
    intro j
    rcases le_total i j with l|l
    · exact (sub j).trans (md l)
    exact (ma l).trans (sub i)
  have lim : Tendsto (fun i : ℕ => P.price*(1/2:ℝ)^(i+n)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (P.price:ℝ))).mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp
          (tendsto_add_atTop_nat n))
  refine ⟨R,sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto' lim ?_) (abs_nonneg _)))⟩
  intro i
  have m : P.velocity (d i) ≤ x := (seq i).property.lo
  have v : x ≤ P.velocity (a i) := (seq i).property.hi
  have l := P.anti (top i)
  have u : P.velocity R ≤ P.velocity (a i) := P.anti (Set.subset_iUnion a i)
  refine le_trans ?_ (P.tail (R := a i) (T := d i) (i+n)
    (fun _ h e => (show _ ∨ _ from h).resolve_left e))
  rw [abs_le]
  constructor <;> linarith

theorem interval : ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Icc a b, ∃ R, P.velocity R = x := by
  obtain ⟨n,hn,h⟩ := P.smaller
  refine ⟨P.velocity (flood ∅ n),P.velocity ∅,?_,fun _ hx =>
    P.interpolate h ⟨fun _ e => False.elim e,hx.1,hx.2⟩⟩
  have p := P.whole (R := ∅) (T := flood ∅ n) (Set.empty_subset _) hn
    (fun _ _ => Set.notMem_empty _) (fun _ e => .inr e.ge)
  exact sub_pos.mp (lt_of_lt_of_le (P.pos _) p)

end Program

theorem Fixed.interval : ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Icc a b, ∃ R, Fixed.velocity R = x := by
  let P : Program Color := {
    velocity := Fixed.velocity
    upper := fun n => 35200*Fixed.tiny^n
    lower := fun n => Fixed.scale*Fixed.mass^n
    price := 35200
    anti := Fixed.velocity_anti
    change := Fixed.one_switch
    whole := Fixed.whole
    tail := Fixed.tail_gap
    pos := by intro n; unfold Fixed.scale Fixed.mass; positivity
    smaller := Fixed.eventually_smaller }
  exact P.interval

end Cheeger.Speed.Route
