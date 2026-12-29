module
public import Proofs.Low
@[expose] public section
noncomputable section
namespace SimplexRemoval.Box
open scoped BigOperators
open Finset Function Filter
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X]

variable {S : Finset J} {a b : (J → X) → ℝ}
def Rect (S : Finset J) (b : (J → X) → ℝ) :=
  ∃ g : Family J X, (∀ j, Face j (g j)) ∧ (∀ j, Bit (g j)) ∧
    ∀ x, ∏ j ∈ S, g j x = b x
def Lower (S : Finset J) (b : (J → X) → ℝ) :=
  ∃ g : Family J X, (∀ j ∈ S, Away (S.erase j) (g j)) ∧ (∀ j ∈ S, Bit (g j)) ∧
    ∀ x, ∏ j ∈ S, g j x = b x

section
omit [Fintype X] [Nonempty X]
omit [Fintype J] in
theorem Rect.mul (h : Rect S a) (k : Rect S b) : Rect S (fun x => a x * b x) := by
  obtain ⟨f,r,t,u⟩ := h
  obtain ⟨g,s,y,v⟩ := k
  refine ⟨fun j x => f j x * g j x,fun j x z => by dsimp; rw [r j x z,s j x z],?_,
    fun x => by rw [prod_mul_distrib,u,v]⟩
  intro j x
  rcases t j x with l|l <;> rcases y j x with z|z <;> simp [l,z]

omit [Fintype J] in
theorem lower_bit (h : Lower S a) : Bit a := by
  obtain ⟨g,_,t,e⟩ := h
  intro x
  rw [← e]
  by_cases z : ∃ j ∈ S, g j x = 0
  · obtain ⟨j,hj,b⟩ := z
    exact Or.inl (prod_eq_zero hj b)
  exact Or.inr (prod_eq_one fun j hj => (t j hj x).resolve_left fun b => z ⟨j,hj,b⟩)

omit [Fintype J] in
theorem lower_away (h : Lower S a) : Away S a := by
  obtain ⟨g,p,_,e⟩ := h
  intro x y he
  rw [← e,← e]
  exact prod_congr rfl fun j hj => p j hj _ _ fun i hi => he i (mem_of_mem_erase hi)

omit [Fintype J] in
theorem frozen (h : Rect S b) (y : J → X) :
    Lower S (fun x => b (mix (y,x) S)) := by
  obtain ⟨g,f,d,r⟩ := h
  refine ⟨fun j x => g j (mix (y,x) S),?_,fun j _ x => d j _,fun x => r _⟩
  intro j hj x z p
  dsimp only
  rw [← f j (mix (y,x) S) (z j)]
  congr 1
  funext i
  by_cases e : i = j
  · simp [mix,e,hj]
  by_cases hi : i ∈ S
  · simp [mix,hi,e,p i (mem_erase.mpr ⟨e,hi⟩)]
  simp [mix,e,hi]
end

theorem freeze (h : Rect S b) {w : (J → X) → ℝ} (p : Away S w) :
    ∃ v, Lower S v ∧ |𝔼 x, w x * b x| ≤ |𝔼 x, w x * v x| := by
  let t (q : Pair J X) : Pair J X := (mix q S,mix q.swap S)
  have e : Involutive t := by
    intro q; ext j <;> by_cases hj : j ∈ S <;> simp [t,mix,hj]
  have u := Fintype.expect_equiv e.toPerm (fun q => w q.1 * b q.1)
    (fun q => w q.2 * b (t q).1) (fun q => by
      change _ = w (t q).2 * b (t (t q)).1
      rw [e q,p q.1 (t q).2 (fun j hj => by simp [t,mix,hj])])
  rw [pair_mean,pair_mean (fun q => w q.2 * b (t q).1)] at u
  simp only [Fintype.expect_const] at u
  let z (y : J → X) := 𝔼 x, w x * b (mix (y,x) S)
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun y => |z y|) univ_nonempty
  refine ⟨_,frozen h y,?_⟩
  rw [u]
  change |𝔼 x, z x| ≤ |z y|
  apply abs_le.mpr
  constructor
  · simpa using expect_le_expect (s:=univ) (fun i hi => (abs_le.mp (hy i hi)).1)
  simpa using expect_le_expect (s:=univ) (fun i hi => (abs_le.mp (hy i hi)).2)
end SimplexRemoval.Box
