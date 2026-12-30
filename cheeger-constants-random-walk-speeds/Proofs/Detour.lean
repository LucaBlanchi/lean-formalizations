module

public import Proofs.Edit

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {α ι H : Type} [Group H] (b : ι → H)

/-- A chain to the terminal point, using no other vertex twice. -/
inductive Chain (z : H) : H → Finset H → Prop
  | stop : Chain z z ∅
  | step {x S} (i : ι) : x ≠ z → x ∉ S → Chain z (x*b i) S → Chain z x (insert x S)

lemma chain {x y : H} {s : List (Option ι)} (hy : y ∈ foot b x s) :
    ∃ S, S ⊆ foot b x s ∧ finish b x s ∉ S ∧ Chain b (finish b x s) y S := by
  induction s generalizing x y with
  | nil =>
    simp only [foot,mem_singleton] at hy
    subst y
    exact ⟨∅,empty_subset _,notMem_empty _,by rw [finish_nil]; exact .stop⟩
  | cons j s ih =>
    cases j with
    | none =>
      rw [foot_none] at hy ⊢
      rw [finish_cons,jump_none,mul_one]
      exact ih hy
    | some i =>
      rw [foot,jump_some] at hy ⊢
      rw [finish_cons,jump_some]
      by_cases h : y ∈ foot b (x*b i) s
      · obtain ⟨S,sub,ne,p⟩ := ih h
        exact ⟨S,sub.trans (subset_insert ..),ne,p⟩
      have e := (mem_insert.mp hy).resolve_right h
      subst y
      obtain ⟨S,sub,ne,p⟩ := ih (start_mem b (x*b i) s)
      have nx : x ≠ finish b (x*b i) s := fun e => h (Set.mem_of_eq_of_mem e (finish_mem b (x*b i) s))
      exact ⟨insert x S,insert_subset_insert x sub,by simp [Ne.symm nx,ne],
        .step i nx (fun he => h (sub he)) p⟩

variable {b}

lemma Link.initial {x y : H} {n : ℕ} (p : Link b x y n) {t : H} {i : ι}
    (e : t * b i = x) : Link b t y (n+1) := by
  induction p with
  | nil => rw [← e]; exact .next i .nil
  | next j _ ih => exact .next j ih

def options (b : ι → H) (z : H) (f : H → Bit) (x : H) :=
  {n | ∃ y, Link b x y n ∧ (y = z ∨ f y ≠ 1)}

def detour (b : ι → H) (z : H) (f : H → Bit) (x : H) := sInf (options b z f x)

variable {x z : H} {S : Finset H} (f : H → Bit)

lemma Chain.possible (p : Chain b z x S) : (options b z f x).Nonempty := by
  induction p with
  | stop => exact ⟨0,z,.nil,.inl rfl⟩
  | step i _ _ _ ih =>
    obtain ⟨n,y,q,r⟩ := ih
    exact ⟨n+1,y,q.initial (i := i) rfl,r⟩

lemma Chain.best (p : Chain b z x S) :
    ∃ y, Link b x y (detour b z f x) ∧ (y = z ∨ f y ≠ 1) :=
  Nat.sInf_mem (p.possible f)

lemma detour_end (e : x = z ∨ f x ≠ 1) : detour b z f x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s := options b z f x) ⟨x,.nil,e⟩)

lemma detour_step {i : ι} (p : Chain b z (x*b i) S) :
    detour b z f x ≤ detour b z f (x*b i) + 1 := by
  obtain ⟨y,q,r⟩ := p.best f
  exact Nat.sInf_le (s := options b z f x) ⟨y,q.initial (i := i) rfl,r⟩

def dark (E : Finset H) (g : H → Bit) := ∀ y ∈ E, g y = 1

omit [Group H] in
@[simp] lemma dark_empty : dark ∅ f := by simp [dark]
omit [Group H] in
lemma dark_insert (x : H) (E : Finset H) :
    dark (insert x E) f ↔ f x = 1 ∧ dark E f := by simp [dark]

/-- At each new vertex the chance of needing another step halves.
This remains true on an extra event of weight W, provided the stated
joint probabilities hold. -/
theorem Chain.expected (p : Chain b z x S) {V : Finset H} (sub : S ⊆ V)
    (t : Trial α) (m : α → H → Bit) (W : α → ℝ) (pos : ∀ a, 0 ≤ W a)
    (c : ℝ) (hc : 0 ≤ c)
    (indep : ∀ E ⊆ V, t.avg (fun a => if dark E (m a) then W a else 0) = c*(1/2)^E.card)
    (E : Finset H) (ev : E ⊆ V) (es : Disjoint E S) :
    t.avg (fun a => if dark E (m a) then W a * (detour b z (m a) x : ℝ) else 0)
      ≤ c*(1/2)^E.card := by
  induction p generalizing E with
  | stop =>
    simp only [detour_end (z := z) _ (.inl rfl),Nat.cast_zero,mul_zero,ite_self,Trial.avg_const]
    positivity
  | @step x S i _ hx q ih =>
    have ex : x ∉ E := fun h => disjoint_left.mp es h (mem_insert_self ..)
    have de : Disjoint (insert x E) S :=
      disjoint_insert_left.mpr ⟨hx,es.mono_right (subset_insert ..)⟩
    have vi : insert x E ⊆ V := insert_subset (sub (mem_insert_self ..)) ev
    specialize ih ((subset_insert ..).trans sub) _ vi de
    have eq (a : α) :
        (if dark E (m a) then W a * (detour b z (m a) x : ℝ) else 0) ≤
          (if dark (insert x E) (m a) then W a else 0) +
          (if dark (insert x E) (m a) then W a * (detour b z (m a) (x*b i) : ℝ) else 0) := by
      by_cases h : dark E (m a)
      · by_cases j : m a x = 1
        · rw [ite_eq_left h,ite_eq_left ((dark_insert ..).mpr ⟨j,h⟩),
            ite_eq_left ((dark_insert ..).mpr ⟨j,h⟩)]
          have le : (detour b z (m a) x : ℝ) ≤ (detour b z (m a) (x*b i) : ℝ)+1 :=
            by exact_mod_cast detour_step (m a) q
          nlinarith [mul_le_mul_of_nonneg_left le (pos a)]
        simp [h,dark_insert,j,detour_end (z := z) (m a) (.inr j)]
      simp [dark_insert,h]
    refine (t.mono eq).trans ?_
    rw [Trial.avg_add,indep _ vi]
    refine (add_le_add le_rfl ih).trans ?_
    rw [card_insert_of_notMem ex,pow_succ]
    exact le_of_eq (by ring)

end Cheeger.Speed.Route
