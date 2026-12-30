module
public import Proofs.Bands.Polygon
public import Proofs.Cyclic
public import Mathlib.Order.Zorn
@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {K : Type*} [Group K] {C : Set (K × ℝ)} {x y : K} {a b : ℝ}

/-- Lower bounds on a character, without requiring the group to be abelian. -/
structure Sound (C : Set (K × ℝ)) : Prop where
  unit : (1,0) ∈ C
  mul : ∀ {x y : K} {a b : ℝ}, (x,a) ∈ C → (y,b) ∈ C → (x*y,a+b) ∈ C
  comm : ∀ x y : K, (⁅x,y⁆,0) ∈ C
  check : ∀ {a : ℝ}, (1,a) ∈ C → a ≤ 0

lemma Sound.pow (h : Sound C) (e : (x,a) ∈ C) (n : ℕ) : (x^n,n*a) ∈ C := by
  induction n with
  | zero => simpa using h.unit
  | succ n ih => simpa [pow_succ,add_mul] using h.mul ih e

lemma Sound.cj (h : Sound C) (e : (x,a) ∈ C) (t : K) : (t*x*t⁻¹,a) ∈ C := by
  simpa [commutatorElement_def] using h.mul (h.comm t x) e

lemma Sound.pair (h : Sound C) (e : (x,a) ∈ C) (f : (x⁻¹,b) ∈ C) : a+b ≤ 0 :=
  h.check (by simpa using h.mul e f)

lemma enlarge (h : Sound C) : ∃ U, C ⊆ U ∧ Maximal Sound U := by
  refine zorn_subset_nonempty {V | Sound V} ?_ C h
  intro c hc chain ne
  obtain ⟨U,hu⟩ := ne
  have t : Sound U := hc hu
  refine ⟨⋃₀ c,?_,fun a ha => Set.subset_sUnion_of_mem ha⟩
  refine ⟨Set.subset_sUnion_of_mem hu t.unit,?_,fun x y => Set.subset_sUnion_of_mem hu (t.comm x y),?_⟩
  · intro x y a b e f
    obtain ⟨L,hl,u⟩ := Set.mem_sUnion.mp e
    obtain ⟨M,hm,v⟩ := Set.mem_sUnion.mp f
    obtain ⟨N,hn,l,m⟩ := chain.directedOn L hl M hm
    exact Set.mem_sUnion.mpr ⟨N,hn,(show Sound N from hc hn).mul (l u) (m v)⟩
  intro a e
  obtain ⟨L,hl,u⟩ := Set.mem_sUnion.mp e
  exact (show Sound L from hc hl).check u

def adjoin (C : Set (K × ℝ)) (x : K) (a : ℝ) :=
  {p : K × ℝ | ∃ (y : K) (b : ℝ) (n : ℕ), (y,b) ∈ C ∧ p = (y*x^n,b+n*a)}

lemma rejects (h : Maximal Sound C) (e : (x,a) ∉ C) :
    ∃ (n : ℕ) (b : ℝ), 0 < n ∧ ((x^n)⁻¹,b) ∈ C ∧ 0 < b+n*a := by
  by_contra! no
  have sub : C ⊆ adjoin C x a := fun ⟨y,b⟩ he => ⟨y,b,0,he,by simp⟩
  have t := h.1
  apply e
  suffices hh : Sound (adjoin C x a) by
    rw [h.eq_of_le hh sub]
    exact ⟨1,0,1,t.unit,by simp⟩
  refine ⟨sub t.unit,?_,fun g k => sub (t.comm g k),?_⟩
  · rintro _ _ _ _ ⟨g,b,n,hg,e1⟩ ⟨k,c,m,hk,e2⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e2
    exact ⟨_,_,n+m,t.mul hg (t.cj hk (x^n)),by
      congr 1
      · simp [pow_add,mul_assoc]
      push_cast;ring⟩
  rintro a' ⟨y,b,n,hy,he⟩
  obtain ⟨g,rfl⟩ := Prod.mk.inj he
  rw [eq_comm,mul_eq_one_iff_eq_inv] at g
  subst y
  cases n with
  | zero => simpa using t.check (a := b) (by simpa using hy)
  | succ n => exact no _ _ (by omega) hy

lemma total (h : Maximal Sound C) (x : K) (a : ℝ) :
    (x,a) ∈ C ∨ (x⁻¹,-a) ∈ C := by
  by_contra! e
  obtain ⟨n,b,hn,u,hu⟩ := rejects h e.1
  obtain ⟨m,c,hm,v,hv⟩ := rejects h e.2
  rw [inv_pow,inv_inv] at v
  have eq := h.1.pow u m
  rw [inv_pow,← pow_mul,mul_comm n m,pow_mul] at eq
  have t := h.1.pair (h.1.pow v n) eq
  linarith [mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hm) hu,mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) hv]

end DiagonalAmalgam.Bands
