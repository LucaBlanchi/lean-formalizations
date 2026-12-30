module

public import Proofs.Ordinary

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {X Y Z M : Type} [AddCommGroup M]
variable {f g : Raw X M} {n : ℕ}

lemma Pure.zero : Pure n (0:Raw X M) := fun _ _ => rfl
lemma Pure.add (h : Pure n f) (k : Pure n g) : Pure n (f+g) := by
  intro l hl; simp [h l hl,k l hl]
lemma Pure.sub (h : Pure n f) (k : Pure n g) : Pure n (f-g) := by
  intro l hl; simp [h l hl,k l hl]
lemma Pure.smul (h : Pure n f) (m : ℕ) : Pure n (m • f) := by
  intro l hl; simp [h l hl]
lemma Pure.took (h : Pure (n+1) f) (x : X) : Pure n (head x f) := by
  intro l hl
  exact h _ (by simp [hl])
lemma Pure.res (h : Pure n f) (p : Y → X) : Pure n (res p f) :=
  fun l hl => h _ (by simpa)
lemma Pure.eq {f : Raw X M} (h : Pure n f) (k : Pure n g)
    (e : ∀ l, l.length = n → f l = g l) : f = g := by
  funext l; by_cases hl : l.length = n
  · exact e l hl
  rw [h _ hl,k _ hl]
lemma Pure.one (h : Pure 0 f) (x : X) : head x f = 0 := by
  funext l; exact h _ (by simp)
lemma Pure.d (h : Pure n f) : Pure (n+1) (d f) := by
  intro l
  induction l generalizing f n with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro hh
    have hl : l.length ≠ n := by simpa using hh
    rw [d_cons,h _ hl]
    cases n with
    | zero => rw [h.one,map_zero,Pi.zero_apply,sub_zero]
    | succ n => rw [ih (h.took x) hl,sub_zero]

def crop (n : ℕ) (f : Raw X M) : Raw X M := fun l => if l.length = n then f l else 0
lemma pure_crop (n : ℕ) (f : Raw X M) : Pure n (crop n f) :=
  fun _l hl => ite_eq_right hl
lemma crop_d (n : ℕ) (f : Raw X M) : d (crop n f) = crop (n+1) (d f) := by
  apply (pure_crop n f).d.eq (pure_crop _ _)
  intro l hl
  induction n generalizing f l with
  | zero =>
    rcases l with _|⟨x,l⟩
    · simp at hl
    simp at hl; subst l; simp [d_cons,crop]
  | succ n ih =>
    rcases l with _|⟨x,l⟩
    · simp at hl
    simp at hl
    have e : head x (crop (n+1) f) = crop n (head x f) := by funext l; simp [head,crop]
    rw [d_cons,e,ih _ _ hl]; simp [crop,hl,d_cons]

end ProfiniteFibres.Ordinary
