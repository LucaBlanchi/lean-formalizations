module
public import Proofs.Bands.Scale

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

universe u v
variable {I : Type v} {A : Bool → Type u} [∀ i, Group (A i)] {B : Type u} [Group B]
variable {φ : ∀ i, B →* A i} {x y : I} {i j : Bool}
variable {q : ∀ i, Dual (A i)} {w t : List (PushoutI φ)} {m k : ℕ} {a b : ℝ}

variable {d : ℝ} {M : Set ((ℕ → PushoutI φ) × ℝ)}

lemma Named.mul {K : Type*} [Group K] {C : Set (K × ℝ)} (h : Sound C)
    {x y : K} (e : Named C x) (f : Named C y) : Named C (x*y) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := e
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := f
  exact ⟨⟨_,h.mul ha hc⟩,⟨_,by rw [mul_inv_rev];exact h.mul hd hb⟩⟩

lemma seq_vertex (hq : ∀ i, QM d (q i)) (h : Limit φ q d ⊆ M) (i : Bool) (x : A i) :
    Exact M (seqPow (PushoutI.of i x)) (q i (atom x)) := by
  refine ⟨h (atom_pay hq i _),?_⟩
  have t := h (atom_pay hq i x⁻¹)
  have e (x : PushoutI φ) : seqPow x⁻¹ = (seqPow x)⁻¹ := by funext n; exact inv_pow _ _
  rw [map_inv,e,inverse_q (hq i)] at t
  exact t

lemma payable (hd : 0 ≤ d) (hq : ∀ i, QM d (q i)) (H : Sound M)
    (h : Limit φ q d ⊆ M) (x : PushoutI φ) : Named M (seqPow x) := by
  have v (i : Bool) (t : A i) : Named M (seqPow (PushoutI.of i t)) :=
    ⟨⟨_,(seq_vertex hq h i t).lower⟩,⟨_,(seq_vertex hq h i t).upper⟩⟩
  induction x using PushoutI.induction_on with
  | of i t => exact v i t
  | base b => rw [←PushoutI.of_apply_eq_base φ false]; exact v _ _
  | mul x y p r =>
    let z := seqPow x * seqPow y * (seqPow (x*y))⁻¹
    have e : Named M z⁻¹ := ⟨⟨_,h (tri_pay hd x y).2⟩,by
      rw [inv_inv];exact ⟨_,h (tri_pay hd x y).1⟩⟩
    have b := e.mul H (p.mul H r)
    simpa [z,mul_assoc] using b

theorem join_qm (hi : ∀ i, Injective (φ i)) (hd : 0 ≤ d)
    (hq : ∀ i, QM d (q i)) (he : (q false).comp (push (φ false)) = (q true).comp (push (φ true))) :
    ∃ f : Dual (PushoutI φ), QM d f ∧ ∀ i, f.comp (push (PushoutI.of i)) = q i := by
  obtain ⟨U,h,H⟩ := enlarge (safe hi hd hq he)
  choose p hp using fun x => price H (payable hd hq H.1 h x)
  let f := Finsupp.linearCombination ℝ p
  have hf (x : PushoutI φ) : f (atom x) = p x := by simp [f,atom]
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro x n
    rw [hf,hf]
    have eq : seqPow (x^n) = (seqPow x)^n := by
      funext k
      simp only [seqPow,Pi.pow_apply]
      rw [← zpow_natCast,←zpow_mul,mul_comm,zpow_mul,zpow_natCast]
    have t := hp (x^n)
    rw [eq] at t
    exact t.unique H.1 ((hp x).zpow H.1 n)
  · intro g x
    rw [hf,hf]
    have eq : seqPow (g*x*g⁻¹) = (fun _ => g) * seqPow x * (fun _ => g)⁻¹ := by
      funext k; exact conj_pow
    have t := hp (g*x*g⁻¹)
    rw [eq] at t
    exact t.unique H.1 ((hp x).conj H.1 _)
  · intro x y
    rw [hf,hf,hf]
    exact bound_price H.1 (hp x) (hp y) (hp _) (h (tri_pay hd x y).1) (h (tri_pay hd x y).2)
  intro i
  apply dual_ext
  intro x
  rw [LinearMap.comp_apply,push_atom,hf]
  exact (hp _).unique H.1 (seq_vertex hq h _ x)

theorem exact_gluing {G H : Type u} [Group G] [Group H] {l : B →* G} {r : B →* H}
    (hl : Injective l) (hr : Injective r) : Gluing l r (first l r) (second l r) := by
  intro d hd p q hp hq he
  let g : ∀ i, Dual (family G H i) := fun i => match i with
    | false => p
    | true => q
  have h : ∀ i, QM d (g i) := by rintro (_|_);exact hp;exact hq
  obtain ⟨f,hf,e⟩ := join_qm (legs_injective l r hl hr) hd h he
  exact ⟨f,hf,e false,e true⟩

end DiagonalAmalgam.Bands
