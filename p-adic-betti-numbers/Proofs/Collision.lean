module

public import Proofs.Pattern

@[expose] public noncomputable section

namespace PadicBetti.Power.Pattern

open FreeGroup Filter

variable {I A : Type} [DecidableEq A] (P : Pattern I A)

def Hit (j : Sign I) (y : ℕ → FreeGroup A) :=
  ∀ k : ℕ, ∀ᶠ n in atTop, copies (P.block j) k <+: (y n).toWord

lemma diverges {j : Sign I} {y : ℕ → FreeGroup A} (h : P.Hit j y) (x : FreeGroup A) :
    ∀ᶠ n in atTop, x*y n ≠ 1 := by
  filter_upwards [h (x⁻¹.toWord.length+1)] with n hn
  intro he
  rw [← inv_eq_of_mul_eq_one_right he] at hn
  exact Nat.not_succ_le_self _ ((P.long j _).trans hn.length_le)

lemma collision {i j : Sign I} {x y : FreeGroup A}
    (hy : copies (P.block j) (x.toWord.length+1) <+: y.toWord)
    (hx : copies (P.block i)
      (x.toWord.length+(copies (P.block j) x.toWord.length ++ P.lead j).length+2)
      <+: (x*y).toWord) :
    i=j ∧ ∃ m : ℤ, P.elem i ^ m = x := by
  let k := x.toWord.length
  let p := copies (P.block j) k ++ P.lead j
  let l := [(P.r j.1,true),(P.s j.1,j.2)]
  have he : p ++ l <+: y.toWord := (P.long_prefix _ _).trans hy
  obtain ⟨d,u,v,ha,hb,hc⟩ := split_mul x y
  have hd : d.length + u.length = k := by unfold k; rw [ha,List.length_append,invRev_length]
  have hl : k ≤ p.length := (P.long j k).trans (by simp [p])
  have hg : u <+: p := precedes (show u <+: y.toWord from ⟨v,hb.symm⟩)
    ((List.prefix_append p l).trans he) (by omega)
  obtain ⟨a,ha'⟩ := hg
  have hh : u.length + a.length = p.length := by rw [← ha',List.length_append]
  have hp : (d ++ a) ++ l <+: (x*y).toWord := by
    obtain ⟨b,hb'⟩ := he
    rw [← ha',hb,List.append_assoc,List.append_assoc] at hb'
    have e := List.append_cancel_left hb'
    exact ⟨b,by simp [hc,← e]⟩
  have hr : ((d ++ a) ++ l).length ≤ (copies (P.block i) (k+p.length+2)).length := by
    apply le_trans _ (P.long _ _)
    rw [List.length_append,List.length_append,show l.length=2 from rfl]; omega
  obtain ⟨e,g,t,ht⟩ := P.display (precedes hp hx hr)
  have heq : i = j := Prod.ext e.symm (congrArg (Prod.snd (α:=A)) g.symm)
  subst j
  refine ⟨rfl,⟨(t:ℤ)-k,?_⟩⟩
  have eq : x * FreeGroup.mk p = FreeGroup.mk (d++a) := by
    have e' : x = FreeGroup.mk d * (FreeGroup.mk u)⁻¹ := by
      conv => lhs; rw [← mk_toWord (x:=x),ha,app,rev]
    rw [e',← ha',app,app,mul_assoc,inv_mul_cancel_left]
  dsimp only [p] at eq
  rw [ht,app,app,copies_mk,copies_mk,← mul_assoc] at eq
  rw [zpow_sub,zpow_natCast,zpow_natCast,mul_inv_eq_iff_eq_mul]
  exact (mul_right_cancel eq).symm

end PadicBetti.Power.Pattern
