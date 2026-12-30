module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section

namespace TwoProfiles.Tests

abbrev Vec (p n : ℕ) := Fin (n+1) → ZMod p

namespace Vec
variable {p n : ℕ} [Fact p.Prime]

def shift : Vec p n →+ Vec p n where
  toFun x i := if h : i.val + 1 < n+1 then x ⟨_,h⟩ else 0
  map_zero' := by funext i; split <;> rfl
  map_add' x y := by funext i; simp only [Pi.add_apply]; split <;> simp

lemma end_of_chain (P : Vec p n → Prop) (h : ∀ x, P x → P (shift x))
    (x : Vec p n) (hx : x ≠ 0) (hp : P x) : ∃ y, y ≠ 0 ∧ P y ∧ shift y = 0 := by
  have zero (k : ℕ) (i : Fin (n+1)) (hi : n+1 ≤ i.val+k) :
      (shift^[k] x) i = 0 := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change (if h : i.val + 1 < n+1 then (shift^[k] x) ⟨_,h⟩ else 0) = 0
      split
      · apply ih; dsimp; omega
      · rfl
  by_contra he
  have every (k : ℕ) : shift^[k] x ≠ 0 ∧ P (shift^[k] x) := by
    induction k with
    | zero => exact ⟨hx,hp⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨fun hz => he ⟨_,ih.1,ih.2,hz⟩,h _ ih.2⟩
  exact (every (n+1)).1 (funext fun i => zero _ i (by omega))

lemma kernel {x : Vec p n} (hx : shift x = 0)
    (i : Fin (n+1)) (hi : i ≠ 0) : x i = 0 := by
  have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
  have hj : i.val-1 < n+1 := by omega
  have e := congrFun hx ⟨_,hj⟩
  change (if h : i.val-1+1 < n+1 then x ⟨_,h⟩ else 0) = 0 at e
  rw [dite_eq_left (show i.val-1+1 < n+1 by omega)] at e
  exact (congrArg x (show i = ⟨i.val-1+1,by omega⟩ by apply Fin.ext; dsimp; omega)).trans e

lemma line {x y : Vec p n} (hx : shift x = 0) (hy : shift y = 0) (hn : y ≠ 0) :
    ∃ c : ZMod p, x = c • y := by
  have e : y 0 ≠ 0 := by
    intro he
    apply hn
    funext i
    by_cases hi : i = 0
    · subst i; exact he
    exact kernel hy i hi
  refine ⟨x 0 / y 0,?_⟩
  funext i
  change x i = x 0 / y 0 * y i
  by_cases hi : i = 0
  · subst i
    rw [div_mul_cancel₀ _ e]
  rw [kernel hx i hi,kernel hy i hi,mul_zero]

/-- Every idempotent commuting with one nilpotent Jordan block is trivial.
Both a nonzero kernel and a nonzero image would meet the same line. -/
theorem local_idempotent (f : Vec p n →+ Vec p n) (he : ∀ x, f (f x) = f x)
    (hf : ∀ x, f (shift x) = shift (f x)) :
    (∀ x, f x = 0) ∨ ∀ x, f x = x := by
  by_cases h : ∀ x, f x = 0
  · exact Or.inl h
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨u,hu,hu',ku⟩ := end_of_chain (fun x => f x = x)
    (fun x e => by rw [hf,e]) (f x) hx (he x)
  right
  intro y
  by_contra hy
  obtain ⟨v,hv,hv',kv⟩ := end_of_chain (fun x => f x = 0)
    (fun x e => by rw [hf,e,map_zero]) (f y-y) (sub_ne_zero.mpr hy)
    (by rw [map_sub,he,sub_self])
  obtain ⟨c,rfl⟩ := line ku kv hv
  apply hu
  rw [← hu',ZMod.map_smul f c v,hv',smul_zero]

end Vec
end TwoProfiles.Tests
