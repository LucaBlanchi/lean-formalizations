module

public import Proofs.Arithmetic

@[expose] public section
namespace CyclicBar
variable {G : Type*}

@[simp] theorem eval_cons (a : Word G) (z : Chain G) (f : Word G → F) :
    eval (a::z) f = f a + eval z f := rfl

@[simp] theorem eval_nil (f : Word G → F) : eval [] f = 0 := rfl

@[simp] theorem eval_append (z z' : Chain G) (f : Word G → F) :
    eval (z ++ z') f = eval z f + eval z' f := by simp [eval]

@[simp] theorem eval_map (z : Chain G) (u : Word G → Word G) (f : Word G → F) :
    eval (z.map u) f = eval z (fun w => f (u w)) := by simp [eval,Function.comp_def]

theorem eval_add (z : Chain G) (f g : Word G → F) :
    eval z (fun w => f w + g w) = eval z f + eval z g := List.sum_map_add

theorem eval_congr {z : Chain G} {f g : Word G → F}
    (h : ∀ w ∈ z, f w = g w) : eval z f = eval z g := by
  exact congrArg List.sum (List.map_congr_left h)

theorem eval_zero {z : Chain G} {f : Word G → F}
    (h : ∀ w ∈ z, f w = 0) : eval z f = 0 := by
  induction z with
  | nil => rfl
  | cons w z ih =>
    rw [eval_cons,h w (by simp),zero_add]
    exact ih fun a ha => h _ (List.mem_cons_of_mem _ ha)

def cut (c : G → G → F) : Chain G → Chain G
  | [] => []
  | (a::b::w)::z => if c a b = 1 then w :: cut c z else cut c z
  | _::z => cut c z

theorem eval_cut (z : Chain G) (c : G → G → F) (f : Word G → F) :
    eval (cut c z) f = eval z (prepend c f) := by
  induction z with
  | nil => rfl
  | cons w z ih =>
    rcases w with _|⟨a,_|⟨b,w⟩⟩
    · simp [cut,prepend,ih]
    · simp [cut,prepend,ih]
    · rcases choice_bit (c a b) with h|h <;> simp [cut,h,prepend,ih]

theorem uniform_cut {z : Chain G} (c : G → G → F) {n : ℕ} (u : Uniform z (n+2)) :
    Uniform (cut c z) n := by
  induction z with
  | nil => simp [Uniform,cut]
  | cons w z ih =>
    have h := u w (by simp)
    have k := ih (fun a ha => u _ (List.mem_cons_of_mem _ ha))
    rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp at h
    rw [cut]; split
    · intro v hv; rcases List.mem_cons.mp hv with rfl|e
      · exact h
      · exact k v e
    · exact k

theorem cut_size {z : Chain G} (c : G → G → F) {n : ℕ} (u : Uniform z (n+2)) :
    (cut c z).length + (cut (fun a b => c a b + 1) z).length = z.length := by
  induction z with
  | nil => rfl
  | cons w z ih =>
    have h := u w (by simp)
    have k := ih (fun a ha => u _ (List.mem_cons_of_mem _ ha))
    rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp at h
    rcases choice_bit (c a b) with e|e <;> simp [cut,e,CharTwo.add_self_eq_zero] <;> omega

variable [Add G]

def TwoClosed (c : G → G → F) := ∀ a b d : G, c a b + c (a+b) d = c a (b+d) + c b d

theorem TwoClosed.other {c : G → G → F} (h : TwoClosed c) :
    TwoClosed (fun a b => c a b + 1) := by
  intro a b d
  have := h a b d
  grind

theorem rest_mul (f : Word G → F) (x : F) (w : Word G) :
    rest (fun v => x * f v) w = x * rest f w := by
  induction w generalizing f with
  | nil => simp [rest]
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [rest,ih (fun v => f (a::v)),mul_add]

theorem delta_prepend (a b d : G) (w : Word G) (f : Word G → F)
    {c : G → G → F} (h : TwoClosed c) :
    delta (prepend c f) (a::b::d::w) = c a b * delta f (d::w) := by
  have := h a b d
  simp only [delta,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,rest,prepend]
  rw [rest_mul]
  grind

theorem delta_prepend_short (a b : G) (c : G → G → F) (f : Word G → F) :
    delta (prepend c f) [a,b] = c a b * delta f [] := by
  simp [delta,prepend,rest]

theorem cycle_cut {z : Chain G} (hz : Cycle z) {n : ℕ} (u : Uniform z (n+2))
    {c : G → G → F} (h : TwoClosed c) : Cycle (cut c z) := by
  intro f
  rw [eval_cut,← hz (prepend c f)]
  refine eval_congr ?_
  intro w hw
  have e := u _ hw
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp at e
  cases w with
  | nil => exact (delta_prepend_short a b c f).symm
  | cons d w => exact (delta_prepend a b d w f h).symm

def Coclosed (n : ℕ) (f : Word G → F) := ∀ w : Word G, w.length = n + 1 → delta f w = 0

theorem pair_transfer {z : Chain G} (hz : Cycle z) {n : ℕ} (u : Uniform z (n+2))
    (c : G → G → F) {f : Word G → F} (hf : Coclosed n f) :
    eval (cut (fun a b => c a b + 1) z) f = eval (cut c z) f := by
  rw [eval_cut,eval_cut,← zero_add (eval z (prepend c f)),← hz (fun v => f v.tail),← eval_add]
  refine eval_congr ?_
  intro w hw
  have e := u _ hw
  rcases w with _|⟨a,_|⟨b,w⟩⟩ <;> simp at e
  have zf := hf (b::w) (by simp [e])
  simp only [delta,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,rest,prepend] at zf ⊢
  grind

end CyclicBar
