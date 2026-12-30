module
public import Proofs.Bands.Cubic

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {q : ∀ i, Dual (A i)} {w t : List (PushoutI φ)} {m k : ℕ} {a b : ℝ}

open scoped commutatorElement

def Pay (φ : ∀ i, B →* A i) (q : ∀ i, Dual (A i)) (z : PushoutI φ) (m : ℕ) (a : ℝ) :=
  ∃ w, Charges φ q w m a ∧ w.prod = z

lemma Pay.mul {z t : PushoutI φ} (p : Pay φ q z m a) (r : Pay φ q t k b) :
    Pay φ q (z*t) (m+k) (a+b) := by
  obtain ⟨w,h,rfl⟩ := p
  obtain ⟨t,g,rfl⟩ := r
  exact ⟨_,h.add g,prod_append⟩

lemma pay_free {z : PushoutI φ} (h : Budget m z) : Pay φ q z m 0 := by
  induction h with
  | unit => exact ⟨_,Charges.nil,rfl⟩
  | comm x y =>
    have e : [x,x⁻¹,y,y⁻¹] ~ [x,y,x⁻¹,y⁻¹] := (Perm.swap _ _ _).cons _
    have a := ((Charges.pair (φ := φ) (q := q) x).add (Charges.pair y)).perm e
    rw [add_zero] at a
    exact ⟨_,a,by simp [commutatorElement_def,mul_assoc]⟩
  | mul _ _ i j => simpa only [add_zero] using i.mul j

def Limit (φ : ∀ i, B →* A i) (q : ∀ i, Dual (A i)) (d : ℝ) :
    Set ((ℕ → PushoutI φ) × ℝ) :=
  {p | ∃ c : ℝ, ∀ n : ℕ, ∃ m a, Pay φ q (p.1 n) m a ∧
        (3:ℝ)^n*p.2 ≤ a - (m:ℝ)*d + c}

variable {d : ℝ}

lemma safe (hi : ∀ i, Injective (φ i)) (hd : 0 ≤ d)
    (hq : ∀ i, QM d (q i)) (he : (q false).comp (push (φ false)) = (q true).comp (push (φ true))) :
    Sound (Limit φ q d) := by
  constructor
  · exact ⟨0,fun _ => ⟨_,_,pay_free .unit,by simp⟩⟩
  · rintro x y u v ⟨e,h⟩ ⟨f,g⟩
    refine ⟨e+f,fun n => ?_⟩
    obtain ⟨m,a,ha,ea⟩ := h n
    obtain ⟨k,b,hb,eb⟩ := g n
    exact ⟨_,_,ha.mul hb,by push_cast;linarith⟩
  · intro x y
    refine ⟨2*d,fun n => ⟨2,0,?_,by push_cast;linarith⟩⟩
    simp only [commutatorElement_def,Pi.mul_apply,Pi.inv_apply]
    exact pay_free (Budget.comm (x n) (y n))
  rintro a ⟨c,h⟩
  by_contra! hpos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c/a) (by norm_num : (1:ℝ) < 3)
  obtain ⟨m,b,⟨w,hb,hw⟩,e⟩ := h n
  have t := polygon hi hd hq he hb hw
  linarith [(div_lt_iff₀ hpos).mp hn]

def seqPow {K : Type*} [Group K] (x : K) (n : ℕ) := x^(3^n:ℕ)
lemma tri_pay (hd : 0 ≤ d) (x y : PushoutI φ) :
    (seqPow x * seqPow y * (seqPow (x*y))⁻¹,-d) ∈ Limit φ q d ∧
    ((seqPow x * seqPow y * (seqPow (x*y))⁻¹)⁻¹,-d) ∈ Limit φ q d := by
  have c (n : ℕ) : (3:ℝ)^n * -d ≤ 0 - (↑(3^n-1 : ℕ):ℝ)*d + 0 := by
    have e : (↑(3^n-1 : ℕ):ℝ) ≤ 3^n := by exact_mod_cast Nat.sub_le (3^n) 1
    linarith [mul_le_mul_of_nonneg_right e hd]
  refine ⟨⟨0,fun n => ⟨_,_,pay_free (geometric n x y).symm,c n⟩⟩,
    ⟨0,fun n => ⟨_,_,pay_free (Budget.inv (Gap.symm (geometric n x y))),c n⟩⟩⟩

lemma atom_pay (hq : ∀ i, QM d (q i)) (i : Bool) (x : A i) :
    (seqPow (PushoutI.of (φ := φ) i x), q i (atom x)) ∈ Limit φ q d := by
  refine ⟨d,fun n => ⟨1,q i (atom (x^(3^n:ℕ))),⟨_,Charges.vertex φ _ _,?_⟩,?_⟩⟩
  · simp [seqPow]
  have e := (hq i).power x ((3^n:ℕ) : ℤ)
  rw [zpow_natCast] at e
  push_cast at e
  simpa using e.ge

end DiagonalAmalgam.Bands
