module

public import Proofs.Vertical
public import Proofs.Spectrum
public import Proofs.Radial

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

variable {G H : Type} [Group G] [Group H] {S : Finset G} {T : Finset H}

/-- A positive super-solution for the averaging operator. -/
def Weight (S : Finset G) (r : ℝ) :=
  ∃ f : G → ℝ, (∀ x, 0 < f x) ∧ ∀ x, (∑ s ∈ S, f (s*x)) ≤ r*S.card*f x

variable {r t : ℝ}
lemma Weight.pair (a : Weight S r) (b : Weight T t) : Weight (S ×ˢ T) (r*t) := by
  obtain ⟨f,p,u⟩ := a
  obtain ⟨g,q,v⟩ := b
  refine ⟨fun z => f z.1 * g z.2,fun _ => mul_pos (p _) (q _),?_⟩
  rintro ⟨x,y⟩
  rw [sum_product,card_product,Nat.cast_mul]
  simp only [Prod.fst_mul,Prod.snd_mul,← mul_sum,← sum_mul]
  have pf : 0 ≤ ∑ s ∈ S, f (s*x) := sum_nonneg fun _ _ => (p _).le
  have pg : 0 ≤ ∑ s ∈ T, g (s*y) := sum_nonneg fun _ _ => (q _).le
  exact (mul_le_mul (u x) (v y) pg (pf.trans (u x))).trans_eq (by ring)

lemma Weight.left (a : Weight S r) (T : Finset H) : Weight (S ×ˢ T) r := by
  have e : Weight T 1 := ⟨fun _ => 1,by simp,by simp⟩
  simpa using a.pair e

lemma sum_inverse (sym : ∀ s ∈ S, s⁻¹ ∈ S) (f : G → ℝ) :
    (∑ s ∈ S, f s⁻¹) = ∑ s ∈ S, f s := by
  exact sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) sym sym (fun _ _ => inv_inv _)
    (fun _ _ => inv_inv _) (fun _ _ => rfl)

theorem Weight.cheeger (a : Weight S r) (sym : ∀ s ∈ S, s⁻¹ ∈ S) (E : Finset G) :
    (1-r)*S.card*E.card ≤ cost S E := by
  obtain ⟨f,p,h⟩ := a
  let u (s x : G) := f (s*x)/(2*f x)
  have pos (s x) : 0 ≤ u s x := div_nonneg (p _).le (by have := p x; positivity)
  have edge (s x : G) : 1 ≤ u s x + u s⁻¹ (s*x) := by
    unfold u
    rw [inv_mul_cancel_left]
    have := p x
    have := p (s*x)
    field_simp
    nlinarith [sq_nonneg (f x-f (s*x))]
  have inn (x) : ∑ s ∈ S, (u s x + u s⁻¹ x) ≤ r*S.card := by
    rw [sum_add_distrib,sum_inverse sym (fun s => u s x)]
    simp only [u,div_eq_mul_inv,← sum_mul]
    have := p x
    field_simp
    linarith [h x]
  have e : (∑ s ∈ S, inside s E) ≤ r*S.card*E.card := by
    refine le_trans (sum_le_sum (fun s (_ : s ∈ S) =>
      count_edges s E _ _ (pos s) (pos s⁻¹) (edge s))) ?_
    rw [sum_comm]
    exact (sum_le_sum (fun x (_ : x ∈ E) => inn x)).trans_eq (by simp [mul_comm])
  linarith [costs S E]

lemma sharp_exists (S : Finset G) : ∃ h, Sharp S h := by
  let A := {a : ℝ | ∃ E : Finset G, E.Nonempty ∧ cost S E / E.card = a}
  have ne : A.Nonempty := ⟨_,{1},singleton_nonempty _,rfl⟩
  have bd : BddBelow A := by
    refine ⟨0,?_⟩
    rintro a ⟨E,_,rfl⟩
    exact div_nonneg (sum_nonneg fun _ _ => by unfold outside; positivity) (by positivity)
  refine ⟨sInf A,?_,?_⟩
  · intro E
    rcases eq_empty_or_nonempty E with rfl|e
    · simp [cost,outside]
    have := card_pos.mpr e
    exact (le_div_iff₀ (by positivity)).mp (csInf_le bd ⟨E,e,rfl⟩)
  intro ε pos
  obtain ⟨_,⟨E,e,rfl⟩,le⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ pos)
  have := card_pos.mpr e
  exact ⟨E,e,(div_le_iff₀ (by positivity)).mp le.le⟩

lemma sharp_bounds {h : ℝ} (a : Sharp S h) (w : Weight S r) (sym : ∀ s ∈ S, s⁻¹ ∈ S) :
    (1-r)*S.card ≤ h ∧ h ≤ S.card := by
  constructor
  · by_contra! e
    obtain ⟨E,m,le⟩ := a.2 (((1-r)*S.card-h)/2) (by linarith)
    have p : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr m
    linarith [w.cheeger sym E,mul_lt_mul_of_pos_right e p]
  have e := costs S {1}
  have l := a.1 {1}
  have u : 0 ≤ ∑ s ∈ S, inside s {1} := sum_nonneg fun _ _ => by unfold inside; positivity
  simp only [card_singleton,Nat.cast_one,mul_one] at e l
  linarith

end Cheeger.Speed
