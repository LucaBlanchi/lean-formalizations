module
public import Proofs.Bands.Force
public import Proofs.Length
@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {K : Type*} [Group K] {C E : Set (K × ℝ)} {x y : K} {a b : ℝ}

def batch (w : List K) (m : ℕ) := (w.map (fun x => x^m)).prod

@[simp] lemma batch_cons (x : K) (w : List K) (m : ℕ) :
    batch (x::w) m = x^m * batch w m := rfl
@[simp] lemma batch_zero (w : List K) : batch w 0 = 1 := by
  induction w <;>simp_all [batch]

lemma Gap.middle (x y : K) : Gap 2 (x*y) (y*x) := by
  rw [Gap,mul_inv_rev,← mul_assoc]
  exact .comm _ _

lemma batches (w : List K) (n m : ℕ) :
    Gap (2*w.length) (batch w n * batch w m) (batch w (n+m)) := by
  induction w with
  | nil => simp [batch,Gap];exact .unit
  | cons x w ih =>
    have e := (((Gap.middle (batch w n) (x^m)).after (batch w m)).before (x^n)).step
      (by rw [mul_assoc,← mul_assoc (x^n),← pow_add];exact ih.before _ :
         Gap (2*w.length) (x^n * (x^m * batch w n * batch w m)) (x^(n+m) * batch w (n+m)))
    rw [length_cons,batch_cons,batch_cons,batch_cons,mul_assoc]
    simpa only [mul_assoc,show 2*(w.length+1) = 2+2*w.length by omega] using e

lemma many (w : List K) (n k : ℕ) :
    Gap (2*w.length*k) ((batch w n)^k) (batch w (n*k)) := by
  induction k with
  | zero => simp [Gap];exact .unit
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact (ih.after _).step (batches w _ _)

lemma Budget.cost {G : Type} [Group G] {x : G} {m : ℕ} (h : Budget m x) :
    ∃ k, m = 2*k ∧ Rot.Cost k x := by
  induction h with
  | unit => exact ⟨0,rfl,rfl⟩
  | comm u v => exact ⟨1,rfl,Rot.single _ _⟩
  | mul _ _ hl hr =>
    obtain ⟨k,rfl,hk⟩ := hl
    obtain ⟨j,rfl,hj⟩ := hr
    exact ⟨k+j,by omega,hk.add hj⟩

def toll (K : Type*) [Group K] : Set ((ℕ → K) × ℝ) :=
  {p | ∃ c : ℝ, ∀ n : ℕ, ∃ m : ℕ, Budget m (p.1 n) ∧ (3:ℝ)^n*p.2 + m ≤ c}

lemma toll_sound : Sound (toll K) := by
  constructor
  · exact ⟨0,fun _ => ⟨_,.unit,by simp⟩⟩
  · rintro x y u v ⟨e,h⟩ ⟨f,g⟩
    refine ⟨e+f,fun n => ?_⟩
    obtain ⟨m,ha,ea⟩ := h n
    obtain ⟨k,hb,eb⟩ := g n
    exact ⟨_,ha.mul hb,by push_cast;linarith⟩
  · intro x y
    exact ⟨2,fun n => ⟨_,Budget.comm (x n) (y n),by simp⟩⟩
  rintro a ⟨c,h⟩
  by_contra! hpos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (c/a) (by norm_num : (1:ℝ) < 3)
  obtain ⟨m,_,e⟩ := h n
  linarith [(div_lt_iff₀ hpos).mp hn,Nat.cast_nonneg (α := ℝ) m]

lemma toll_inv (z : ℕ → K) (a : ℝ) (h : (z,a) ∈ toll K) : (z⁻¹,a) ∈ toll K := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun n => ?_⟩
  obtain ⟨m,h,e⟩ := h n
  exact ⟨_,h.inv,e⟩

end DiagonalAmalgam.Bands
