module

public import Proofs.Corners

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

/-- Two nonnegative real counts hit (X,X*y) exactly. -/
lemma real_counts {h j u v X y : ℝ} (p : 0 < h) (q : 0 < j) (l : u < y*h)
    (r : y*j < v) (x : 0 ≤ X) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a*h + b*j = X ∧ a*u + b*v = X*y := by
  let D := h*v-j*u
  have pos : 0 < D := by
    unfold D
    linarith [mul_lt_mul_of_pos_left l q,mul_lt_mul_of_pos_left r p]
  refine ⟨X*(v-y*j)/D,X*(y*h-u)/D,?_,?_,?_,?_⟩
  · have := sub_pos.mpr r; positivity
  · have := sub_pos.mpr l; positivity
  · field_simp; unfold D; ring
  field_simp; unfold D; ring

lemma rounded_counts {h j u v X y : ℝ} (p : 0 < h) (q : 0 < j) (l : u < y*h)
    (r : y*j < v) (x : 0 ≤ X) (cu : 0 ≤ u) (cv : 0 ≤ v) :
    ∃ a b : ℕ, (a*h+b*j ≤ X ∧ X ≤ a*h+b*j+(h+j)) ∧
      (a*u+b*v ≤ X*y ∧ X*y ≤ a*u+b*v+(u+v)) := by
  obtain ⟨a,b,ap,bp,e,f⟩ := real_counts p q l r x
  have bounds (c d : ℝ) (cp : 0 ≤ c) (dp : 0 ≤ d) :
      ⌊a⌋₊*c + ⌊b⌋₊*d ≤ a*c+b*d ∧ a*c+b*d ≤ ⌊a⌋₊*c+⌊b⌋₊*d+(c+d) := by
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_right (Nat.floor_le ap) cp)
        (mul_le_mul_of_nonneg_right (Nat.floor_le bp) dp)
    linarith [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one a).le cp,
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one b).le dp]
  exact ⟨⌊a⌋₊,⌊b⌋₊,by simpa only [e] using bounds h j p.le q.le,
    by simpa only [f] using bounds u v cu cv⟩

lemma normalized_iff {G : Type} [Group G] {S : Finset G} {d : ℕ} (p : 0 < d) {x : ℝ} :
    IsGLB {a | ∃ E : Finset G, E.Nonempty ∧ cost S E / (d * (E.card : ℝ)) = a} x ↔
      Sharp S (d*x) := by
  constructor
  · intro l
    constructor
    · intro E
      rcases eq_empty_or_nonempty E with rfl|e
      · simp [cost,outside]
      have := card_pos.mpr e
      have h : x ≤ cost S E/(d*(E.card:ℝ)) := l.1 ⟨E,e,rfl⟩
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    intro ε pos
    by_contra! contra
    have e : x + ε/d ≤ x := by
      apply l.2
      rintro _ ⟨E,m,rfl⟩
      have := card_pos.mpr m
      rw [le_div_iff₀ (by positivity),← mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)]
      linarith [contra _ m]
    exact (not_lt_of_ge e) (lt_add_of_pos_right _ (by positivity))
  rintro ⟨l,u⟩
  constructor
  · rintro _ ⟨E,m,rfl⟩
    have := card_pos.mpr m
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [l E]
  intro y hy
  by_contra! e
  have pos := sub_pos.mpr e
  obtain ⟨E,m,le⟩ := u (d*(y-x)/2) (by positivity)
  have := card_pos.mpr m
  have b : y ≤ cost S E / (d*(E.card:ℝ)) := hy ⟨E,m,rfl⟩
  have a : 0 < d*(y-x)*(E.card:ℝ) := by positivity
  linarith [(le_div_iff₀ (by positivity)).mp b]

lemma correction {d : ℕ} (p : 6 ≤ d) {x : ℝ} (l : 1 ≤ x) (h : x ≤ d-4) :
    ∃ w : ℝ, Track false d x w := by
  have dp : 0 < d := by omega
  have eq : d*(x/d) = x := mul_div_cancel₀ _ (by positivity)
  obtain ⟨G,i,S,g,c,f⟩ := Cheeger.interval p (c := x/d) (by rw [eq]; exact l)
    (by rw [eq]; exact h)
  have b := (normalized_iff dp).mp f
  rw [eq] at b
  obtain ⟨v,_,s⟩ := speed_exists (card_pos.mp (by omega : 0 < S.card))
  exact ⟨_,.inr ⟨dp,G,i,S,v,g,c,b,s,rfl,by simp⟩⟩

end Cheeger.Speed
