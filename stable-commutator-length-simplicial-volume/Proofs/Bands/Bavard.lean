module
public import Proofs.Bands.Words

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {G : Type} [Group G] {w : List G} {r : ℝ}

def path (w : List G) (n : ℕ) := batch w (3^n)

lemma bounded_powers (hr : ∀ (n k : ℕ), Rot.Cost k (batch w n) → n*r ≤ 2*k + w.length)
    (j : ℕ) (b : ℝ) (h : (((path w)^j)⁻¹,b) ∈ toll G) :
    b+j*r ≤ 0 := by
  obtain ⟨c,h⟩ := toll_inv _ _ h
  by_contra! p
  let L : ℕ := 2*w.length*j
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((c+L+w.length)/(b+j*r)) (by norm_num : (1:ℝ) < 3)
  obtain ⟨m,e,t⟩ := h n
  change Budget m (((path w)^j)⁻¹⁻¹ n) at e
  rw [inv_inv,Pi.pow_apply,path] at e
  have he : Budget (L+m) (batch w (3^n*j)) := by
    have hu := Budget.mul (Gap.symm (many w (3^n) j)) e
    simpa [L,mul_assoc] using hu
  obtain ⟨k,hk,hc⟩ := he.cost
  have he' : (L:ℝ)+m = 2*k := by exact_mod_cast hk
  have hu := hr _ _ hc
  push_cast at hu
  linarith [(div_lt_iff₀ p).mp hn]

lemma q_from_char (P : (ℕ → G) → ℝ) (hP : ∀ x y, P (x*y) = P x + P y)
    (ht : ∀ x b, (x,b) ∈ toll G → b ≤ P x) :
    ∃ f : Dual G, QM 1 f ∧ ∀ x, f (atom x) = P (seqPow x) := by
  let F : (ℕ → G) →* Multiplicative ℝ := MonoidHom.mk' (fun x => Multiplicative.ofAdd (P x))
    (fun x y => congrArg Multiplicative.ofAdd (hP x y))
  have inv (x : ℕ → G) : P x⁻¹ = -P x := congrArg Multiplicative.toAdd (map_inv F x)
  have pow (x : ℕ → G) (n : ℤ) : P (x^n) = n*P x := by
    have e := congrArg Multiplicative.toAdd (map_zpow F x n)
    rw [toAdd_zpow,zsmul_eq_mul] at e
    exact e
  let f := Finsupp.linearCombination ℝ (fun x => P (seqPow x))
  have he (x : G) : f (atom x) = P (seqPow x) := by simp [atom,f]
  refine ⟨f,⟨?_,?_,?_⟩,he⟩
  · intro x n
    rw [he,he,← pow]
    congr 1; funext k
    simp only [seqPow,Pi.pow_apply]
    rw [← zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast]
  · intro a x
    have eq : seqPow (a*x*a⁻¹) = (fun _ => a) * seqPow x * (fun _ => a)⁻¹ := by
      funext k; exact conj_pow
    rw [he,he,eq,hP,hP,inv]; ring
  intro x y
  let z := seqPow x * seqPow y * (seqPow (x*y))⁻¹
  have h : (z,-1) ∈ toll G := by
    refine ⟨0,fun n => ⟨_,(geometric n x y).symm,?_⟩⟩
    have hn : (↑(3^n-1 : ℕ):ℝ) ≤ 3^n := by exact_mod_cast Nat.sub_le (3^n) 1
    linarith
  have l := ht z _ h
  have u := ht z⁻¹ _ (toll_inv _ _ h)
  rw [inv] at u
  unfold z at l u
  rw [hP,hP,inv] at l u
  rw [he,he,he,abs_le]
  constructor <;>linarith

lemma bavard_lower (hr : ∀ (n k : ℕ), Rot.Cost k (batch w n) → n*r ≤ 2*k + w.length) :
    ∃ f : Dual G, QM 1 f ∧ r ≤ sumOn (fun x => f (atom x)) w := by
  obtain ⟨C,h,H,e,u⟩ := force toll_sound (path w) r toll_inv (bounded_powers hr)
  obtain ⟨P,hP,t⟩ := supports H
  have ht (x : ℕ → G) (b : ℝ) (hb : (x,b) ∈ toll G) : b ≤ P x :=
    t _ _ ⟨⟨_,h hb⟩,⟨_,h (toll_inv x b hb)⟩⟩ (h hb)
  obtain ⟨f,hf,he⟩ := q_from_char P hP ht
  have eq (l : List G) : P (path l) = sumOn (fun x => f (atom x)) l := by
    induction l with
    | nil =>
      have h := hP 1 1
      rw [one_mul] at h
      rw [show path ([] : List G) = 1 from rfl,show P 1 = 0 by linarith]
      simp [sumOn]
    | cons x l ih =>
      rw [show path (x::l) = seqPow x * path l from rfl,hP,ih,sumOn_cons,he]
  exact ⟨f,hf,by rw [← eq]; exact t _ _ e u⟩

end DiagonalAmalgam.Bands
