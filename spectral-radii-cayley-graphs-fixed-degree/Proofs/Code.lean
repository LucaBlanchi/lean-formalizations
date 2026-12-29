module
public import Proofs.Columns

@[expose] public section
open List Function
namespace SpectralRadii.Code

def digit (t : Option Color) (b : Bool) : Color :=
  if t = some 2 then (if b then 3 else 4)
  else if t = some 3 then (if b then 2 else 4)
  else if b then 2 else 3

theorem digits : ∀ t b, digit t b ≠ 0 ∧ digit t b ≠ 1 ∧ some (digit t b) ≠ t := by
  decide

def tailWord : List Bool → List Color
  | [] => []
  | b::bs => digit (tailWord bs).head? b :: tailWord bs

theorem injective_tail : Injective tailWord := by
  have hd : ∀ t i j, digit t i = digit t j → i = j := by decide
  intro l
  induction l with
  | nil => intro m h; cases m <;> simp_all [tailWord]
  | cons i l ih =>
    rintro (_|⟨j,m⟩) h
    · simp [tailWord] at h
    · simp only [tailWord,cons.injEq] at h
      have := ih h.2
      subst m; rw [hd _ _ _ h.1]

@[simp] theorem tail_length (b : List Bool) : (tailWord b).length = b.length := by
  induction b <;> simp_all [tailWord]

theorem tail_avoids (b : List Bool) (x : Color) (hx : x ∈ tailWord b) : x ≠ 0 ∧ x ≠ 1 := by
  induction b with
  | nil => simp [tailWord] at hx
  | cons i b ih =>
    rw [tailWord] at hx
    rcases mem_cons.mp hx with rfl|h
    · exact ⟨(digits _ _).1,(digits _ _).2.1⟩
    · exact ih h

theorem cons_chain {i : Color} {l : List Color} (h : some i ≠ l.head?)
    (hc : l.IsChain (· ≠ ·)) : (i::l).IsChain (· ≠ ·) := by
  cases l with
  | nil => simp
  | cons j l => exact .cons_cons (by simpa using h) hc

theorem tail_chain (b : List Bool) : (tailWord b).IsChain (· ≠ ·) := by
  induction b with
  | nil => simp [tailWord]
  | cons i b ih => exact cons_chain (digits _ _).2.2 ih

def marker : ℕ → List Color
  | 0 => []
  | q+1 => 0::1::marker q

@[simp] theorem marker_length (q : ℕ) : (marker q).length = 2*q := by
  induction q <;> simp_all [marker]; omega

def word (q : ℕ) (b : List Bool) := marker q ++ tailWord b

theorem chain (q : ℕ) (b : List Bool) : (word q b).IsChain (· ≠ ·) := by
  induction q with
  | zero => exact tail_chain b
  | succ q ih =>
    apply List.IsChain.cons_cons (by decide : (0:Color) ≠ 1)
    apply cons_chain _ ih
    intro h
    cases q with
    | zero =>
      have hm : (1:Color) ∈ tailWord b := by
        cases e : tailWord b <;> simp [word,marker,e] at h ⊢
        exact Or.inl h
      exact (tail_avoids b _ hm).2 rfl
    | succ q => simp [word,marker] at h

theorem not_reverse {q r : ℕ} (hr : 0 < r) {a b : List Bool} (ha : 0 < a.length) :
    (word q a).reverse ≠ word r b := by
  have hn : (tailWord a).reverse ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [length_reverse,tail_length,length_nil] at this
    omega
  intro he
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨x,l,hx⟩ := List.exists_cons_of_ne_nil hn
    have mem : x ∈ tailWord a := by rw [← mem_reverse,hx]; simp
    simp only [word,reverse_append,hx,cons_append,marker,cons.injEq] at he
    exact (tail_avoids _ _ mem).1 he.1

end SpectralRadii.Code
