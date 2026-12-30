module

public import Proofs.EndTail
public import Mathlib.Algebra.Group.Conj

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter
variable {G : Type} [Group G] {s : G → Prop} {a b : G}

def Grid (a b : G) := ∀ g h : G, ∀ i j k l : ℕ,
  g*a^i = h*a^j → g*b^k = h*b^l → g = h

def defect (s : G → Prop) (a : G) := {g | ¬ (s g ↔ s (g*a))}

lemma parallel (hs : Almost s) (ha : Escapes a) (hb : Escapes b) (hab : Commute b a)
    (hi : Grid a b) {c : G → Prop} (hc : ∀ g, ∀ᶠ n : ℕ in atTop, s (g*a^n) ↔ c g)
    (g : G) : ∀ᶠ n : ℕ in atTop, s (g*b^n) ↔ c g := by
  let X := {n : ℕ | ¬ (s (g*b^n) ↔ c g)}
  have : Finite (defect s a) := hs a
  have hh (n : X) : ∃ k : ℕ, (g*b^n.val)*a^k ∈ defect s a :=
    hits hc _ (fun h => n.property (h.trans (ray_agrees hs ha hc (hab.pow_left _) _)))
  choose t ht using hh
  let v : X → defect s a := fun n => ⟨_,ht n⟩
  have hv : Function.Injective v := by
    intro x y he
    have hg := hi (g*b^x.val) (g*b^y.val) (t x) (t y) y.val x.val
      (congrArg Subtype.val he) (by rw [mul_assoc,mul_assoc,← pow_add,← pow_add,Nat.add_comm])
    exact Subtype.ext (hb (mul_left_cancel hg))
  have hf : X.Finite := Finite.of_injective v hv
  obtain ⟨k,hk⟩ := hf.bddAbove
  exact eventually_atTop.2 ⟨k+1,fun n hn => Classical.byContradiction fun h => Nat.not_lt_of_ge (hk h) hn⟩

lemma grid_finite (hs : Almost s) (ha : Escapes a) (hb : Escapes b) (hab : Commute b a)
    (hi : Grid a b) {c : G → Prop} (hc : ∀ g, ∀ᶠ n : ℕ in atTop, s (g*a^n) ↔ c g) :
    {g | ¬ (s g ↔ c g)}.Finite := by
  let X := {g | ¬ (s g ↔ c g)}
  have : Finite (defect s a) := hs a
  have : Finite (defect s b) := hs b
  choose i hi' using fun g : X => hits hc g.val g.property
  choose j hj using fun g : X => hits (parallel hs ha hb hab hi hc) g.val g.property
  let v : X → defect s a × defect s b := fun g => (⟨_,hi' g⟩,⟨_,hj g⟩)
  have he : Function.Injective v := by
    intro x y e
    exact Subtype.ext (hi _ _ (i x) (i y) (j x) (j y)
      (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.val) e))
  exact Finite.of_injective _ he

lemma grid_end (ha : Escapes a) (hb : Escapes b) (hab : Commute b a)
    (hi : Grid a b) (hn : ∀ x : G, Commute (x⁻¹*a*x) a) : OneEnd G := by
  intro s hs
  choose c hc using ray (s:=s) hs ha
  have hf := grid_finite hs ha hb hab hi hc
  have he (x : G) : c x ↔ c 1 := by
    have hv : Function.Injective (fun y : G => y*x) := fun _ _ e => mul_right_cancel e
    obtain ⟨n,h,h',h''⟩ := ((hc 1).and ((ha.shift 1 _ (hs x)).and
      (ha.shift 1 _ (hf.preimage hv.injOn)))).exists
    have hh : s (1 * a^n*x) ↔ c (1 * a^n*x) := not_not.mp h''
    have hy : 1*a^n*x = x*(x⁻¹*a*x)^n := by
      have e : (x⁻¹*a*x)^n = x⁻¹*a^n*x := by simpa using (conj_pow (a:=x⁻¹) (b:=a) (i:=n))
      rw [one_mul,e]; simp [mul_assoc]
    have hu := ray_agrees hs ha hc ((hn x).pow_left n) x
    rw [← hy] at hu
    exact hu.symm.trans (hh.symm.trans ((not_not.mp h').symm.trans h))
  exact ⟨c 1,hf.subset (fun x hx h => hx (h.trans (he x)))⟩

end ProfiniteFibres.Tower
