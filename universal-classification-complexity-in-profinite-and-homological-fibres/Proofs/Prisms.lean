module

public import Proofs.Supported

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {X Y Z M : Type} [AddCommGroup M]
variable {f g : Raw X M} {n : ℕ}

def step (p q : X → Y) (f : Raw Y M) : Raw X M
  | [] => 0
  | x::l => res q (head (p x) f) (x::l) - step p q (head (p x) f) l

variable (p q : X → Y)

lemma step_add (f g : Raw Y M) : step p q (f+g) = step p q f + step p q g := by
  funext l
  induction l generalizing f g with
  | nil => simp [step]
  | cons x l ih =>
    rw [Pi.add_apply,step,step,step,head_add,map_add,ih,Pi.add_apply,Pi.add_apply]
    abel
lemma step_zero : step p q (0:Raw Y M) = 0 := by
  have e := step_add p q (0:Raw Y M) 0
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)
def K : Raw Y M →+ Raw X M := ⟨⟨step p q,step_zero p q⟩,step_add p q⟩

lemma k_cons (f : Raw Y M) (x : X) (l : List X) : K p q f (x::l) =
    res q (head (p x) f) (x::l) - K p q (head (p x) f) l := rfl
@[simp] lemma k_nil (f : Raw Y M) : K p q f [] = 0 := rfl
lemma head_k (f : Raw Y M) (x : X) : head x (K p q f) =
    head x (res q (head (p x) f)) - K p q (head (p x) f) := rfl

lemma prism (f : Raw Y M) : d (K p q f) + K p q (d f) = res q f - res p f := by
  funext l
  induction l generalizing f with
  | nil => rw [Pi.add_apply,d_nil,k_nil,Pi.sub_apply,res_apply,res_apply]; simp
  | cons x l ih =>
    rw [Pi.add_apply,d_cons,k_cons,head_d,head_k,map_sub,map_sub,map_sub,
      Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,res_d,d_cons]
    specialize ih (head (p x) f)
    rw [Pi.add_apply,Pi.sub_apply] at ih
    rw [Pi.sub_apply,show res p f (x::l) = res p (head (p x) f) l from rfl,← sub_sub_cancel (res q (head (p x) f) l) (res p (head (p x) f) l),← ih]
    abel

lemma Pure.step_down {f : Raw Y M} (h : Pure (n+1) f) : Pure n (K p q f) := by
  intro l
  induction l generalizing n f with
  | nil => exact fun _ => rfl
  | cons x l ih =>
    intro he
    rw [k_cons,(h.took _).res q _ he]
    cases n with
    | zero =>
      have hz : K p q (head (p x) f) = 0 := by
        funext k
        cases k with
        | nil => rfl
        | cons a k => rw [k_cons,(h.took _).one,map_zero,map_zero,Pi.zero_apply,Pi.zero_apply,sub_zero]
      rw [hz,Pi.zero_apply,sub_zero]
    | succ n => rw [ih (h.took _) (by simpa using he),sub_zero]

lemma res_k (a : Z → X) (f : Raw Y M) :
    res a (K p q f) = K (p ∘ a) (q ∘ a) f := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [res_apply,List.map_cons,k_cons,k_cons]
    exact congrArg₂ (·-·) (congrFun (res_res a q (head (p (a x)) f)) (x::l)) (ih _)

lemma k_res (a : Y → Z) (f : Raw Z M) :
    K p q (res a f) = K (a ∘ p) (a ∘ q) f := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => rw [k_cons,k_cons,head_res,res_res,ih]; rfl

end ProfiniteFibres.Ordinary
