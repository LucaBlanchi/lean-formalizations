module

public import Proofs.Base

@[expose] public section
namespace CyclicBar

variable {G : Type*}

def split4 (c : G → G → F) : Weighted G → Weighted G
  | [] => []
  | (p,a::b::w)::z => if c a b = 1 then (p,w) :: split4 c z else split4 c z
  | _::z => split4 c z

def mul4 (c : G → G → F) (f : Word G → R) : Word G → R
  | a::b::w => (c a b).val * f w
  | _ => 0

theorem eval_split4 (z : Weighted G) (c : G → G → F) (f : Word G → R) :
    eval4 (split4 c z) f = eval4 z (mul4 c f) := by
  induction z with
  | nil => rfl
  | cons v z ih =>
    rcases v with ⟨p,_|⟨a,_|⟨b,w⟩⟩⟩
    · simp [split4,mul4,ih]
    · simp [split4,mul4,ih]
    · rcases choice_bit (c a b) with h|h <;> simp [split4,h,mul4,ih,show (ZMod.cast (1:F) : R) = 1 by decide]

theorem uniform_split4 {z : Weighted G} (c : G → G → F) {n : ℕ} (u : Uniform4 z (n+2)) :
    Uniform4 (split4 c z) n := by
  induction z with
  | nil => simp [Uniform4,split4]
  | cons v z ih =>
    have h := u v (by simp)
    have k := ih (fun a ha => u _ (List.mem_cons_of_mem _ ha))
    rcases v with ⟨p,_|⟨a,_|⟨b,w⟩⟩⟩ <;> simp at h
    rw [split4]; split
    · intro v hv; rcases List.mem_cons.mp hv with rfl|e
      · exact h
      · exact k v e
    · exact k

theorem cost_cons (p : R) (w : Word G) (z : Weighted G) :
    cost ((p,w)::z) = cost [(p,w)] + cost z := by
  unfold cost units twos
  simp only [List.filter_cons,List.filter_nil]
  split <;> split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem cost_split4 {z : Weighted G} (c : G → G → F) {n : ℕ} (u : Uniform4 z (n+2)) :
    cost (split4 c z) + cost (split4 (fun a b => c a b + 1) z) = cost z := by
  induction z with
  | nil => rfl
  | cons v z ih =>
    have h := u v (by simp)
    have k := ih (fun a ha => u _ (List.mem_cons_of_mem _ ha))
    rcases v with ⟨p,_|⟨a,_|⟨b,w⟩⟩⟩ <;> simp at h
    have e : cost [(p,a::b::w)] = cost [(p,w)] := by
      unfold cost units twos
      simp only [List.filter_cons,List.filter_nil]
      split <;> split <;> rfl
    rw [cost_cons,e]
    rcases choice_bit (c a b) with t|t
    · simp [split4,t]; rw [cost_cons]; omega
    · simp [split4,t,CharTwo.add_self_eq_zero]; rw [cost_cons]; omega

theorem reduction_split4 (z : Weighted G) (c : G → G → F) :
    reduction (split4 c z) = cut c (reduction z) := by
  induction z with
  | nil => rfl
  | cons v z ih =>
    unfold reduction units at ih ⊢
    rcases v with ⟨p,_|⟨a,_|⟨b,w⟩⟩⟩
    · simp only [List.filter_cons,split4]; split <;> simp [cut,ih]
    · simp only [List.filter_cons,split4]; split <;> simp [cut,ih]
    · by_cases g : c a b = 1 <;> simp only [List.filter_cons,split4,g,↓reduceIte] <;>
        split <;> simp [cut,g,ih]

variable [Add G]

def exactTwo (c : G → G → F) :=
  ∀ a b d : G, (c a b).val + (c (a+b) d).val = (c a (b+d)).val + (c b d).val

theorem exactTwo.other {c : G → G → F} (h : exactTwo c) :
    exactTwo (fun a b => c a b + 1) := by
  have t (x : F) : (x+1).val + x.val = 1 := by revert x; decide
  intro a b d
  have := h a b d
  have := t (c a b)
  have := t (c (a+b) d)
  have := t (c a (b+d))
  have := t (c b d)
  dsimp
  omega

theorem alt_mul (f : Word G → R) (x : R) (w : Word G) :
    alt (fun v => x * f v) w = x * alt f w := by
  induction w generalizing f with
  | nil => simp [alt]
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [alt,ih (fun v => f (a::v)),mul_sub]

theorem delta4_mul (a b d : G) (w : Word G) (f : Word G → R)
    {c : G → G → F} (h : exactTwo c) :
    delta4 (mul4 c f) (a::b::d::w) = (c a b).val * delta4 f (d::w) := by
  have e := congrArg (Nat.cast : ℕ → R) (h a b d)
  push_cast at e
  simp only [delta4,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,alt,mul4]
  rw [alt_mul]
  linear_combination - f w * e

theorem cycle_split4 {z : Weighted G} (hz : Cycle4 z) {n : ℕ} (u : Uniform4 z (n+2))
    {c : G → G → F} (h : exactTwo c) : Cycle4 (split4 c z) := by
  intro f
  rw [eval_split4,← hz (mul4 c f)]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro v hv
  have e := u _ hv
  rcases v with ⟨p,_|⟨a,_|⟨b,w⟩⟩⟩ <;> simp at e
  change p * mul4 c _ _ = p * delta4 _ _
  cases w with
  | nil => simp [mul4,delta4,alt]
  | cons d w => rw [delta4_mul a b d w f h]; rfl

end CyclicBar
