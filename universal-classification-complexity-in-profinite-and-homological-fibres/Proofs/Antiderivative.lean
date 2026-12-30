module

public import Proofs.Shift

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}

def neg (u : ℤ → M) : ℕ → M
  | 0 => 0
  | i+1 => neg u i - u (-(i:ℤ)-1)

def acc (u : ℤ → M) : ℤ → M
  | .ofNat n => Nat.rec (motive:=fun _ => M) 0 (fun i a => a + u i) n
  | .negSucc n => neg u (n+1)

lemma acc_neg (u : ℤ → M) (i : ℕ) : acc u (-(i:ℤ)) = neg u i := by cases i <;> rfl

lemma acc_step (u : ℤ → M) (i : ℤ) : acc u (i+1) = acc u i + u i := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i _ => rfl
  | pred i _ =>
    rw [sub_add_cancel]
    rw [acc_neg,show -(i:ℤ)-1 = -((i+1:ℕ):ℤ) by omega,acc_neg,neg,
      show -((i+1:ℕ):ℤ) = -(i:ℤ)-1 by omega,sub_add_cancel]

lemma acc_zero (i : ℤ) : acc (fun _ => (0:M)) i = 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [acc_step,ih,add_zero]
  | pred i ih =>
    have e := acc_step (fun _ => (0:M)) (-(i:ℤ)-1)
    rw [sub_add_cancel,ih,add_zero] at e
    exact e.symm

def anti (f : Raw (Pair A) M) : Raw (Pair A) M
  | [] => 0
  | x::l => acc (fun i => S (i-x.1.toAdd) f (x::l)) x.1.toAdd

variable {f : Raw (Pair A) M}

omit [CommGroup A] in
lemma anti_eq (h : f [] = 0) : S 1 (anti f) - anti f = f := by
  funext l
  rcases l with _|⟨x,l⟩
  · rw [Pi.sub_apply,h]; change (0:M) - 0 = 0; exact sub_zero _
  rw [Pi.sub_apply,S,res_apply,List.map_cons,anti,anti]
  have hx : (slide 1 x).1.toAdd = 1 + x.1.toAdd := rfl
  have he (i : ℤ) :
      S (i-(slide 1 x).1.toAdd) f (slide 1 x :: l.map (slide 1)) =
      S (i-x.1.toAdd) f (x::l) := by
    change S 1 (S (i-(slide 1 x).1.toAdd) f) (x::l) = _
    rw [← S_add,hx,show 1+(i-(1+x.1.toAdd))=i-x.1.toAdd by omega]
  simp_rw [he]
  rw [hx,add_comm,acc_step,sub_self,S_zero,add_sub_cancel_left]

lemma Fixed.anti {f : Raw (Pair A) M} (h : Fixed f) : Fixed (anti f) := by
  intro a
  funext l
  rcases l with _|⟨x,l⟩
  · rfl
  rw [res_apply,List.map_cons,Ordinary.anti,Ordinary.anti]
  have hx : ((1,a)*x).1 = x.1 := one_mul _
  rw [hx]
  congr 1
  funext i
  exact congrFun (h.shift _ a) (x::l)

omit [CommGroup A] in
lemma Pure.integral (h : Pure n f) : Pure n (anti f) := by
  intro l
  rcases l with _|⟨x,l⟩
  · exact fun _ => rfl
  intro hl
  have he (i : ℤ) : S (i-x.1.toAdd) f (x::l) = 0 := h.res _ _ hl
  rw [anti,funext he,acc_zero]

end ProfiniteFibres.Ordinary
