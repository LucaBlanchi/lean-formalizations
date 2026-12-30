module

public import Proofs.Weight

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

variable {G H : Type} [Group G] [Group H] {A : Finset G} {B : Finset H}

lemma mean_first (A : Finset G) (ne : B.Nonempty) (n : ℕ) (f : G → ℝ) :
    mean (A ×ˢ B) n (fun z => f z.1) = mean A n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [mean,mean,← ih]
    congr 1; funext z
    have := card_pos.mpr ne
    rw [sum_product,card_product,Nat.cast_mul]
    simp only [Prod.fst_mul,sum_const,nsmul_eq_mul,← mul_sum]
    rw [mul_comm (A.card:ℝ),mul_div_mul_left _ _ (by positivity)]

lemma mean_second (ne : A.Nonempty) (B : Finset H) (n : ℕ) (f : H → ℝ) :
    mean (A ×ˢ B) n (fun z => f z.2) = mean B n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [mean,mean,← ih]
    congr 1; funext z
    have := card_pos.mpr ne
    rw [sum_product,card_product,Nat.cast_mul]
    simp only [Prod.snd_mul,sum_const,nsmul_eq_mul]
    rw [mul_div_mul_left _ _ (by positivity)]

structure Block (A : Finset G) (r t : ℝ) : Prop where
  idle : 1 ∈ A
  sym : ∀ g ∈ A, g⁻¹ ∈ A
  path : ∀ x, Path A (length A x) x
  weight : Weight A r
  exp : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, mean A n (fun x => (2:ℝ)^length A x) ≤ C*t^n

variable {r t s : ℝ}
lemma Block.pair (a : Block A r t) (b : Block B s t) : Block (A ×ˢ B) (r*s) t := by
  have p (z : G × H) :
      Path (A ×ˢ B) (max (length A z.1) (length B z.2)) z :=
    ((a.path _).hold a.idle (le_max_left ..)).pair ((b.path _).hold b.idle (le_max_right ..))
  refine ⟨mem_product.mpr ⟨a.idle,b.idle⟩,?_,fun z => (p z).minimal,a.weight.pair b.weight,?_⟩
  · intro z hz
    obtain ⟨l,h⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨a.sym _ l,b.sym _ h⟩
  obtain ⟨C,c,h⟩ := a.exp
  obtain ⟨D,d,l⟩ := b.exp
  refine ⟨C+D,add_nonneg c d,fun n => ?_⟩
  have e (z : G × H) :
      (2:ℝ)^length (A ×ˢ B) z ≤ 2^length A z.1 + 2^length B z.2 := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (p z).upper).trans ?_
    cases le_total (length A z.1) (length B z.2) with
    | inl h => rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    | inr h => rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  refine (mean_mono _ n e).trans ?_
  rw [mean_add,mean_first A ⟨1,b.idle⟩ n (fun x => (2:ℝ)^length A x),
    mean_second ⟨1,a.idle⟩ B n (fun y => (2:ℝ)^length B y),add_mul]
  exact add_le_add (h n) (l n)

lemma Block.power (a : Block A r t) (n : ℕ) :
    ∃ (H : Type) (_ : Group H) (B : Finset H), Block B (r^(n+1)) t := by
  induction n with
  | zero => exact ⟨G,inferInstance,A,by simpa using a⟩
  | succ n ih =>
    obtain ⟨H,i,B,b⟩ := ih
    rw [pow_succ]
    exact ⟨H × G,inferInstance,_,b.pair a⟩

lemma Block.path_product (a : Block A r t) (b : GoodMark B) (ne : B.Nonempty) (z : G × H) :
    ∃ n, Path (A ×ˢ B) n z ∧ n ≤ max (length A z.1) (length B z.2)+1 := by
  obtain ⟨x,hx⟩ := ne
  let k := (length A z.1+1-length B z.2)/2
  have p := (reachable b z.2).pad hx (b.2.1 _ hx) k
  exact ⟨_,((a.path z.1).hold a.idle (by unfold k; omega)).pair p,by unfold k; omega⟩

lemma Block.good (a : Block A r t) (b : GoodMark B) (ne : B.Nonempty) :
    GoodMark (A ×ˢ B) := by
  refine ⟨fun h => b.1 (mem_product.mp h).2,?_,?_⟩
  · intro z hz
    obtain ⟨l,h⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨a.sym _ l,b.2.1 _ h⟩
  apply top_unique
  intro z _
  obtain ⟨_,p,_⟩ := a.path_product b ne z
  exact p.mem

lemma Block.high (a : Block A r t) (b : GoodMark B) (ne : B.Nonempty)
    {v w : ℝ} (p : HasSpeed B v) (q : HasSpeed (A ×ˢ B) w) : v ≤ w := by
  apply le_of_tendsto_of_tendsto p q
  refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← mean_second ⟨1,a.idle⟩]
  apply mean_mono
  intro z
  exact_mod_cast ((reachable (a.good b ne) z).map (MonoidHom.snd G H)
    (T := B) (fun _ h => (mem_product.mp h).2)).upper

end Cheeger.Speed
