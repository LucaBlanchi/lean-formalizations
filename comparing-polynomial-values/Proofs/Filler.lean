module

public import Proofs.Easy
import Mathlib.Tactic.Ring

/-! A monic lift whose low constant survives. The construction works in
any subsemiring of a commutative ring, including uniformly cheap families. -/
@[expose] public noncomputable section
namespace PolyPowers
open Finset

variable {R : Type} [CommRing R] {S : Subsemiring R} {x y v : R} {N : ℕ}

lemma natural (S : Subsemiring R) (n : ℕ) : (n:R) ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa using S.add_mem ih S.one_mem

def Difference (S : Subsemiring R) (x : R) := ∃ a b, a ∈ S ∧ b ∈ S ∧ x = a - b

lemma Difference.from_mem (h : x ∈ S) : Difference S x :=
  ⟨x,0,h,S.zero_mem,(sub_zero _).symm⟩

lemma Difference.add (h : Difference S x) (g : Difference S y) : Difference S (x+y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := g
  exact ⟨a+c,b+d,S.add_mem ha hc,S.add_mem hb hd,by ring⟩

lemma Difference.mul (h : Difference S x) (g : Difference S y) : Difference S (x*y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := g
  exact ⟨a*c+b*d,a*d+b*c,S.add_mem (S.mul_mem ha hc) (S.mul_mem hb hd),
    S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc),by ring⟩

lemma Difference.pow (h : Difference S x) (n : ℕ) : Difference S (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .from_mem S.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma surplus_mul (h : x-1 ∈ S) (g : y-1 ∈ S) : x*y-1 ∈ S := by
  rw [show x*y-1=(x-1)*(y-1)+(x-1)+(y-1) by ring]
  exact S.add_mem (S.add_mem (S.mul_mem h g) h) g

lemma higher (pos : 0 < N) (h : ∀ i, N ≤ i → i ≤ 2*N → x^i-1 ∈ S)
    (n : ℕ) (hn : N ≤ n) : x^n-1 ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2*N
    · exact h n hn small
    rw [← Nat.sub_add_cancel hn,pow_add]
    exact surplus_mul (ih _ (by omega) (by omega)) (h _ le_rfl (by omega))

def Cushion (S : Subsemiring R) (N : ℕ) (x v : R) : Prop :=
  (∀ i ≤ 2*N, v*x^i ∈ S) ∧
  (∀ a ≤ 2*N, ∀ j ≤ 2*N, v^2*x^j + x^(j+1) * (a.choose (j+1) : R) ∈ S)

lemma Cushion.mem (h : Cushion S N x v) : v ∈ S := by
  simpa using h.1 0 (Nat.zero_le _)

/-- Uniformly over any positive perturbation with a fixed upper bound.
This permits prescribing a residue for the new middle coefficient. -/
lemma cushion_exists (pos : 0 < N) (hx : Difference S x)
    (h : ∀ i, N ≤ i → i ≤ 2*N → x^i-1 ∈ S) (q : ℕ) :
    ∃ v, ∀ k, k ∈ S → (q:R)-k ∈ S → Cushion S N x (v+k) := by
  have hd (j : ℕ) := hx.pow j
  unfold Difference at hd
  choose a b ha hb he using hd
  let I := range (2*N+2)
  let B := ∑ j ∈ I, b j
  let U := x^N * (1+B)
  have hm : B ∈ S := S.sum_mem (fun j _ => hb j)
  have ho := S.add_mem S.one_mem hm
  have sep (j : ℕ) (hj : j ≤ 2*N+1) : B + x^j ∈ S := by
    have mem : j ∈ I := mem_range.mpr (by omega)
    unfold B
    rw [he j,← add_sum_erase _ _ mem]
    convert S.add_mem (ha j) (S.sum_mem (t := I.erase j) (f := b) fun i _ => hb i) using 1
    ring
  have term (j : ℕ) : U*x^j-B ∈ S := by
    convert S.add_mem (S.mul_mem (higher pos h (N+j) (by omega)) ho) S.one_mem using 1
    unfold U; rw [pow_add]; ring
  have sqr (j : ℕ) : U^2*x^j-B ∈ S := by
    have t := S.mul_mem (higher pos h (N+N+j) (by omega)) (S.pow_mem ho 2)
    convert S.add_mem t (S.add_mem ho (S.pow_mem hm 2)) using 1
    unfold U; simp only [pow_add]; ring
  let M := (I ×ˢ I).sup fun p => p.1.choose p.2
  let T := q+q^2+M+1
  refine ⟨U*(T:R),?_⟩
  intro k hk hk'
  have tv (j : ℕ) : U*x^j ∈ S := by simpa using S.add_mem (term j) hm
  have tu (j : ℕ) : U^2*x^j ∈ S := by simpa using S.add_mem (sqr j) hm
  constructor
  · intro j hj
    have tk : (T:R)-k ∈ S := by
      convert S.add_mem (natural S (T-q)) hk' using 1
      rw [Nat.cast_sub (by unfold T; omega : q ≤ T)]; ring
    convert S.add_mem (S.mul_mem tk (tv j))
      (S.mul_mem hk (S.add_mem (term j) (sep j (by omega)))) using 1
    ring
  intro i hi j hj
  let C := i.choose (j+1)
  have le : C ≤ M := le_sup (f := fun p : ℕ × ℕ => p.1.choose p.2)
    (show (i,j+1) ∈ I ×ˢ I from mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩)
  have lt : q^2+C ≤ T^2 := by
    exact (by unfold T; omega : q^2+C ≤ T).trans (Nat.le_self_pow (by decide) _)
  have ts : (T:R)^2-k^2-(C:R) ∈ S := by
    convert S.add_mem (natural S (T^2-(q^2+C))) (S.mul_mem hk' (S.add_mem (natural S q) hk)) using 1
    rw [Nat.cast_sub lt]; push_cast; ring
  have cross := S.mul_mem (S.mul_mem (S.mul_mem (natural S 2) (natural S T)) hk) (tv j)
  have big := S.add_mem (S.mul_mem ts (tu j)) cross
  have e := S.mul_mem (S.pow_mem hk 2) (S.add_mem (sqr j) (sep j (by omega)))
  have f := S.mul_mem (natural S C) (S.add_mem (sqr j) (sep (j+1) (by omega)))
  convert S.add_mem (S.add_mem big e) f using 1
  unfold C; push_cast; ring

lemma Cushion.terms (h : Cushion S N x v) {j : ℕ} (hj : j ≤ 2*N)
    {k : ℕ} (hk : 0 < k) : v^k*x^j ∈ S := by
  obtain _|k := k
  · omega
  rw [pow_succ,mul_assoc]
  exact S.mul_mem (S.pow_mem h.mem _) (h.1 _ hj)

lemma chunks (h : Cushion S N x v) (hy : y ∈ S) {k a : ℕ} (hk : 0 < k) (ha : a ≤ 2*N) :
    (v*y)^k*(x+y^2)^a ∈ S := by
  rw [add_pow,mul_sum]
  apply S.sum_mem
  intro j hj
  have := mem_range.mp hj
  convert S.mul_mem (S.mul_mem (h.terms (j := j) (by omega) hk)
    (S.mul_mem (S.pow_mem hy k) (S.pow_mem (S.pow_mem hy 2) (a-j))))
      (natural S (a.choose j)) using 1
  ring

lemma paired (h : Cushion S N x v) (hy : y ∈ S) {a : ℕ} (ha : a+2 ≤ 2*N) :
    (x+y^2)^(a+2) - x^(a+2) + (v*y)^2 * (x+y^2)^a ∈ S := by
  rw [add_pow x _ (a+2),sum_range_succ,sum_range_succ',add_pow x _ a,mul_sum]
  simp only [Nat.choose_self,Nat.sub_self,pow_zero,mul_one,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,
    one_mul]
  rw [add_sub_cancel_right,add_right_comm,←sum_add_distrib]
  refine S.add_mem (S.sum_mem ?_) (S.pow_mem (S.pow_mem hy 2) _)
  intro j hj
  have lj := mem_range.mp hj
  have hj' : j ≤ a := by omega
  have e : 0 < a.choose j := Nat.choose_pos hj'
  have hc := h.2 _ ha j (by omega)
  have extra := S.mul_mem (h.terms (j := j) (by omega) (k := 2) (by decide))
    (natural S (a.choose j - 1))
  convert S.mul_mem (S.add_mem hc extra) (S.pow_mem (S.pow_mem hy 2) (a-j+1)) using 1
  rw [Nat.cast_sub e, Nat.cast_one,show a+2-(j+1) = a-j+1 by omega,pow_succ (y^2)]
  ring

/-- Only the cost of the old power is charged separately. -/
lemma lift_increment (h : Cushion S N x v) (hy : y ∈ S) {a : ℕ} (ha : a ≤ 2*N) :
    (x + v*y + y^2)^a - x^a ∈ S := by
  match a with
  | 0 => simp [S.zero_mem]
  | 1 =>
    rw [pow_one,pow_one,show x+v*y+y^2-x=v*y+y^2 by ring]
    exact S.add_mem (S.mul_mem h.mem hy) (S.pow_mem hy _)
  | a+2 =>
    rw [show x+v*y+y^2=v*y+(x+y^2) by ring,add_pow,sum_range_succ']
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    have key : 1 ∈ range (a+2) := mem_range.mpr (by omega)
    rw [← add_sum_erase _ _ key]
    have e : 0 < (a+2).choose 2 := Nat.choose_pos (by omega)
    have hh := S.mul_mem (chunks h hy (k := 2) (by decide) (a := a) (by omega))
      (natural S ((a+2).choose 2 - 1))
    have rem := S.add_mem (paired h hy ha) hh
    have more : (∑ j ∈ (range (a+2)).erase 1,
      (v*y)^(j+1)*(x+y^2)^(a+2-(j+1))*((a+2).choose (j+1):R)) ∈ S :=
      S.sum_mem (fun j _ => S.mul_mem (chunks h hy (by omega) (by omega)) (natural _ _))
    convert S.add_mem rem more using 1
    rw [Nat.cast_sub e,Nat.cast_one,show a+2-(1+1)=a by omega]
    ring

end PolyPowers
