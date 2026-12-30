module
public import Proofs.Rational

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

@[expose] public noncomputable section

namespace Mnev
variable {N K V : Type}

def value (f : MvPolynomial N ℤ) (x : N → ℝ) : ℝ := MvPolynomial.eval₂ (Int.castRingHom ℝ) x f

inductive Gate (V : Type)
  | input
  | two
  | three
  | add (i j : V)
  | mul (i j : V)

def Gate.accept (y : V → ℝ) (t : ℝ) : Gate V → Prop
  | .input => True
  | .two => t = 2
  | .three => t = 3
  | .add i j => t = y i + y j
  | .mul i j => t = y i * y j

structure Circuit (V N K : Type) where
  gate : V → Gate V
  input : N → Bool → V
  pos : K → V
  neg : K → V
  total : K → V

def Circuit.Ok (c : Circuit V N K) (y : V → ℝ) :=
  ∀ i, 1 < y i ∧ (c.gate i).accept y (y i)

def Circuit.extract (c : Circuit V N K) (y : V → ℝ) (i : N) :=
  y (c.input i true) - y (c.input i false)

structure Compiler (c : Circuit V N K) (f : K → MvPolynomial N ℤ) : Prop where
  produce : ∀ x, ∃ y, c.Ok y ∧ c.extract y = x
  evaluate : ∀ y, c.Ok y → ∀ k, value (f k) (c.extract y) = y (c.pos k) - y (c.neg k)
  sum : ∀ y, c.Ok y → ∀ k, y (c.total k) = y (c.pos k) + y (c.neg k)

  arbitrary : ∀ z : N → Bool → ℝ, (∀ i b, 1 < z i b) → ∃ y, c.Ok y ∧
    ∀ i b, y (c.input i b) = z i b
  rational : ∀ {S : Type} {B : Seed S} {y : S → V → ℝ}, (∀ t, c.Ok (y t)) →
    (∀ i b, Rat B (fun t => y t (c.input i b))) → ∀ i, Rat B (fun t => y t i)

inductive Expr (N : Type)
  | input (i : N) (b : Bool)
  | two
  | three
  | add (i j : Expr N)
  | mul (i j : Expr N)

namespace Expr

def eval (x : N → Bool → ℝ) : Expr N → ℝ
  | .input i b => x i b
  | .two => 2
  | .three => 3
  | .add i j => eval x i + eval x j
  | .mul i j => eval x i * eval x j

lemma eval_gt {x : N → Bool → ℝ} (h : ∀ i b, 1 < x i b) (e : Expr N) : 1 < eval x e := by
  induction e with
  | input => apply h
  | two | three => norm_num [eval]
  | add i j hi hj => rw [eval]; linarith
  | mul i j hi hj => rw [eval]; nlinarith

lemma ints (n : ℤ) : ∃ a b : Expr N, ∀ x, eval x a - eval x b = (n : ℝ) := by
  induction n using Int.induction_on with
  | zero => exact ⟨two,two,by simp⟩
  | succ i e =>
    obtain ⟨a,b,h⟩ := e
    refine ⟨add a three,add b two,fun x => ?_⟩
    simp only [eval,Int.cast_add,Int.cast_one]; linarith [h x]
  | pred i e =>
    obtain ⟨a,b,h⟩ := e
    refine ⟨add a two,add b three,fun x => ?_⟩
    simp only [eval,Int.cast_sub,Int.cast_one]; linarith [h x]

lemma arithmetic (f : MvPolynomial N ℤ) :
    ∃ a b : Expr N, ∀ x, eval x a - eval x b = value f (fun i => x i true - x i false) := by
  induction f using MvPolynomial.induction_on with
  | C n => simpa only [value,MvPolynomial.eval₂_C,Int.coe_castRingHom] using (ints (N := N) n)
  | add f g hf hg =>
    obtain ⟨a,b,h⟩ := hf
    obtain ⟨c,d,l⟩ := hg
    refine ⟨add a c,add b d,fun x => ?_⟩
    simp only [value,MvPolynomial.eval₂_add,eval] at *
    linarith [h x,l x]
  | mul_X f i hf =>
    obtain ⟨a,b,h⟩ := hf
    refine ⟨add (mul a (input i true)) (mul b (input i false)),
      add (mul b (input i true)) (mul a (input i false)),fun x => ?_⟩
    simp only [value,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,eval] at *
    rw [← h x]; ring

def terms : Expr N → Set (Expr N)
  | add i j => insert (add i j) (terms i ∪ terms j)
  | mul i j => insert (mul i j) (terms i ∪ terms j)
  | input i b => {input i b}
  | two => {two}
  | three => {three}

lemma finite_terms (e : Expr N) : (terms e).Finite := by
  induction e with
  | add i j hi hj | mul i j hi hj => rw [terms]; exact (hi.union hj).insert _
  | _ => rw [terms]; apply Set.finite_singleton

lemma self_mem (e : Expr N) : e ∈ terms e := by cases e <;> simp [terms]

lemma closed (f : Expr N) {e : Expr N} (h : e ∈ terms f) : terms e ⊆ terms f := by
  induction f with
  | add i j hi hj | mul i j hi hj =>
    rw [terms] at h ⊢
    rcases h with rfl|a
    · rw [terms]
    rcases a with a|a
    · exact (hi a).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
    exact (hj a).trans (Set.subset_union_right.trans (Set.subset_insert _ _))
  | _ => rw [terms] at h; obtain rfl := Set.mem_singleton_iff.mp h; exact Set.Subset.rfl

def gate (port : Expr N → V) : Expr N → Gate V
  | .input .. => .input
  | .two => .two
  | .three => .three
  | .add i j => .add (port i) (port j)
  | .mul i j => .mul (port i) (port j)

lemma assemble (f : K → MvPolynomial N ℤ) (S : Set (Expr N))
    (a b : K → Expr N)
    (eq : ∀ k x, eval x (a k) - eval x (b k) = value (f k) (fun i => x i true - x i false))
    (two_mem : two ∈ S) (iv : ∀ i t, input i t ∈ S)
    (left : ∀ k, a k ∈ S) (right : ∀ k, b k ∈ S) (sum_mem : ∀ k, add (a k) (b k) ∈ S)
    (cl : ∀ {e}, e ∈ S → terms e ⊆ S) :
    ∃ c : Circuit S N K, Compiler c f := by
  classical
  let port : Expr N → S := fun e => if h : e ∈ S then ⟨e,h⟩ else ⟨two,two_mem⟩
  have pv {e} (h : e ∈ S) : (port e).val = e := by simp [port,h]
  let c : Circuit S N K := ⟨fun i => gate port i.val,fun i t => port (input i t),
    fun k => port (a k),fun k => port (b k),fun k => port (add (a k) (b k))⟩
  have at_gate {y : S → ℝ} (hy : c.Ok y) {e} (h : e ∈ S) :
      (gate port e).accept y (y (port e)) := by
    have := (hy (port e)).2
    change (gate port (port e).val).accept _ _ at this
    rwa [pv h] at this
  have every (z : N → Bool → ℝ) (gt : ∀ i b, 1 < z i b) :
      ∃ y, c.Ok y ∧ ∀ i b, y (c.input i b) = z i b := by
    refine ⟨fun e => eval z e.val, fun e => ⟨eval_gt gt _,?_⟩,?_⟩
    · obtain ⟨e,he⟩ := e
      change Gate.accept _ (eval _ e) (gate port e)
      cases e with
      | add i j | mul i j =>
        have hi := cl he (show i ∈ _ by rw [terms]; exact .inr (.inl (self_mem _)))
        have hj := cl he (show j ∈ _ by rw [terms]; exact .inr (.inr (self_mem _)))
        simp only [gate,Gate.accept,eval,pv hi,pv hj]
      | _ => simp [eval,gate,Gate.accept]
    · intro i b
      simp only [c,pv (iv i b),eval]
  refine ⟨c,?_,?_,?_,every,?_⟩
  · intro x
    let z (i : N) (t : Bool) := if t then x i + (2 + (x i)^2) else 2 + (x i)^2
    have gt : ∀ i t, 1 < z i t := by
      intro i t
      cases t <;> simp only [z,Bool.false_eq_true,ite_false,ite_true] <;> nlinarith [sq_nonneg (x i + 1)]
    obtain ⟨y,hy,ey⟩ := every z gt
    refine ⟨y,hy,?_⟩
    funext i
    simp [Circuit.extract,ey,z]
  · intro y hy k
    let z (i : N) (t : Bool) := y (port (input i t))
    have go (e : Expr N) (h : e ∈ S) : eval z e = y (port e) := by
      induction e with
      | input => rfl
      | add i j hi hj | mul i j hi hj =>
        have li := cl h (show i ∈ _ by rw [terms]; exact .inr (.inl (self_mem _)))
        have lj := cl h (show j ∈ _ by rw [terms]; exact .inr (.inr (self_mem _)))
        rw [eval,hi li,hj lj]
        exact Eq.symm (at_gate hy h)
      | _ => exact Eq.symm (at_gate hy h)
    exact (eq k z).symm.trans (by rw [go _ (left k),go _ (right k)])
  · intro y hy k
    exact at_gate hy (sum_mem k)
  · intro T B y hy h i
    have go (e : Expr N) (he : e ∈ S) : Rat B (fun t => y t (port e)) := by
      induction e with
      | input i b => exact h i b
      | two => exact Rat.two.congr (fun t => Eq.symm (at_gate (hy t) he))
      | three => exact Rat.three.congr (fun t => Eq.symm (at_gate (hy t) he))
      | add i j hi hj | mul i j hi hj =>
        have li := cl he (show i ∈ _ by rw [terms]; exact .inr (.inl (self_mem _)))
        have lj := cl he (show j ∈ _ by rw [terms]; exact .inr (.inr (self_mem _)))
        first
        | exact ((hi li).add (hj lj)).congr (fun t => Eq.symm (at_gate (hy t) he))
        | exact ((hi li).mul (hj lj)).congr (fun t => Eq.symm (at_gate (hy t) he))
    exact (go _ i.property).congr (fun t => congrArg (y t) (Subtype.ext (pv i.property)))

lemma make [Finite N] [Finite K] (f : K → MvPolynomial N ℤ) :
    ∃ V : Type, Finite V ∧ ∃ c : Circuit V N K, Compiler c f := by
  classical
  choose a b eq using fun k => arithmetic (f k)
  let roots := Set.range (fun k => add (a k) (b k)) ∪
    Set.range (fun i : N × Bool => input i.1 i.2) ∪ {two}
  have rf : roots.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_singleton _)
  let S := ⋃ e ∈ roots, terms e
  have fs : S.Finite := rf.biUnion fun i _ => finite_terms i
  have sub (e) (h : e ∈ roots) : terms e ⊆ S := Set.subset_biUnion_of_mem h
  have mem {e} (h : e ∈ roots) : e ∈ S := sub e h (self_mem _)
  have both (k) : add (a k) (b k) ∈ roots := .inl (.inl ⟨k,rfl⟩)
  have left (k) : a k ∈ S := sub _ (both k) (by rw [terms]; exact .inr (.inl (self_mem _)))
  have right (k) : b k ∈ S := sub _ (both k) (by rw [terms]; exact .inr (.inr (self_mem _)))
  have iv (i : N) (t : Bool) : input i t ∈ S := mem (.inl (.inr ⟨(i,t),rfl⟩))
  have cl {e} (h : e ∈ S) : terms e ⊆ S := by
    obtain ⟨l,hl,e'⟩ := Set.mem_iUnion₂.mp h
    exact (closed l e').trans (sub l hl)
  exact ⟨S,fs,assemble f S a b eq (mem (.inr rfl)) iv left right (fun k => mem (both k)) cl⟩

end Expr
end Mnev
