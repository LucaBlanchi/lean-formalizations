module

public import Proofs.TwistReg

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
def Pairing {G M N P : Type} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (ρ : Act G M) (σ : Act G N) (τ : Act G P) (b : M →+ N →+ P) :=
  ∀ a x y, b (ρ a x) (σ a y) = τ a (b x y)

def cup {G M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (b : M →+ N →+ P) (k : ℕ) (f : Raw G M) (g : Raw G N) : Raw G P :=
  fun l => b (f (l.take (k+1))) (g (l.drop k))
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}
variable {σ : Act G N} {τ : Act G P} {b : M →+ N →+ P}
  {f : Raw D M} {g : Raw D N} {k : ℕ}

omit [Group G] [Group D] in
lemma pull_cup (p : G → D) (b : M →+ N →+ P) (k : ℕ) (f : Raw D M) (g : Raw D N) :
    pre p (cup b k f g) = cup b k (pre p f) (pre p g) := by
  funext l; simp [pre,cup]

lemma Reg.cup' (hb : Pairing ρ σ τ b) (hf : Reg p ρ (k+1) f) (hg : Reg p σ (n+1) g) :
    Reg p τ (k+n+1) (cup b k f g) := by
  refine ⟨?_,?_,by simp [cup,hg.2.2]⟩
  · intro l hl
    by_cases h : (l.drop k).length = n+1
    · simp only [List.length_drop] at h; omega
    simp [cup,hg.1 _ h]
  intro a l
  rw [pull_cup,cup,cup,hf.2.1,hg.2.1,hb]

omit [Group D] in
lemma head_cup (b : M →+ N →+ P) (k : ℕ) (f : Raw D M) (g : Raw D N) (a : D) :
    head a (cup b (k+1) f g) = cup b k (head a f) g := rfl

omit [Group D] in
lemma leibniz (b : M →+ N →+ P) (k : ℕ) (f : Raw D M) (g : Raw D N) (h0 : g [] = 0) :
    d (cup b k f g) = cup b (k+1) (d f) g + (-1:ℤ)^k • cup b k f (d g) := by
  induction k generalizing f with
  | zero =>
    funext l
    cases l with
    | nil => simp [cup,h0]
    | cons a l =>
      have hh : head a (cup b 0 f g) = post (b (f [a])) (head a g) := rfl
      rw [d_cons,hh,← post_d,post_app]
      cases l with
      | nil => simp [cup,h0,d_cons]
      | cons x l =>
        simp only [cup,List.take_succ_cons,List.take_zero,List.drop_zero,List.drop_succ_cons,
          Pi.add_apply,pow_zero,one_smul,d_cons,head,d_nil,sub_zero,
          map_sub,AddMonoidHom.sub_apply]
        abel
  | succ k ih =>
    funext l
    cases l with
    | nil => simp [cup,h0]
    | cons a l =>
      rw [d_cons,head_cup,ih,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
      change _ = cup b (k+1) (head a (d f)) g l + _ • cup b k (head a f) (d g) l
      rw [head_d,pow_succ,mul_neg_one,neg_smul]
      simp only [cup,Pi.sub_apply,map_sub,AddMonoidHom.sub_apply]
      abel

end ProfiniteFibres.Ordinary.Twisted
