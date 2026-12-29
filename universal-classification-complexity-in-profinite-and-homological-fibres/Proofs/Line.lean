module

public import Proofs.RankFour
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

abbrev Point := Option ℚ
abbrev V := Space (Fin 2)
abbrev Aut := GL (Fin 2)

def vec {K : Type} (x y : K) : Fin 2 → K := fun i => if i = 0 then x else y
@[simp] theorem vec_z {K : Type} (x y : K) : vec x y 0 = x := rfl
@[simp] theorem vec_o {K : Type} (x y : K) : vec x y 1 = y := rfl

def rep : Point → V
| none => vec 1 0
| some x => vec x 1

def out (v : V) : Point := if v 1 = 0 then none else some (v 0 / v 1)

@[simp] lemma out_rep (x : Point) : out (rep x) = x := by cases x <;> simp [rep,out]

lemma rep_ne (x : Point) : rep x ≠ 0 := by
  intro h; cases x with
  | none => simpa [rep] using congrFun h 0
  | some _ => simpa [rep] using congrFun h 1

lemma out_mul (v : V) {c : ℚ} (hc : c ≠ 0) : out (c • v) = out v := by
  simp [out,hc,mul_div_mul_left]

lemma recover {v : V} (hv : v ≠ 0) : ∃ c : ℚ, c ≠ 0 ∧ v = c • rep (out v) := by
  by_cases he : v 1 = 0
  · have hn : v 0 ≠ 0 := fun h => hv (by funext i; fin_cases i <;> assumption)
    exact ⟨_,hn,by funext i; fin_cases i <;> simp [out,he,rep]⟩
  exact ⟨_,he,by funext i; fin_cases i <;> simp [out,he,rep]; field_simp⟩

def act (T : Aut) (x : Point) := out (T (rep x))

lemma act_out (T : Aut) {v : V} (hv : v ≠ 0) : act T (out v) = out (T v) := by
  obtain ⟨c,hc,e⟩ := recover hv
  conv => rhs; rw [e,map_smul,out_mul _ hc]
  rfl

lemma act_mul (S T : Aut) (x : Point) : act (S*T) x = act S (act T x) :=
  (act_out S ((map_ne_zero_iff T T.injective).mpr (rep_ne x))).symm

@[simp] lemma act_one (x : Point) : act 1 x = x := out_rep x

def proj : Aut →* Equiv.Perm Point where
  toFun T :=
    { toFun := act T
      invFun := act T⁻¹
      left_inv := fun x => by rw [← act_mul,inv_mul_cancel,act_one]
      right_inv := fun x => by rw [← act_mul,mul_inv_cancel,act_one] }
  map_one' := Equiv.ext act_one
  map_mul' S T := Equiv.ext (act_mul S T)

lemma act_affine {T : Aut} (h : proj T none = none) :
    ∃ a b : ℚ, a ≠ 0 ∧ ∀ x : ℚ, proj T (some x) = some (a*x + b) := by
  have hc : T (rep none) 1 = 0 := by
    change out _ = none at h
    simpa [out] using h
  have hd : T (rep (some 0)) 1 ≠ 0 := by
    intro he
    have e : proj T (some 0) = proj T none := by
      rw [h]; change out _ = none; simp [out,he]
    cases (proj T).injective e
  have hn : T (rep none) 0 ≠ 0 := by
    intro he
    apply rep_ne none
    apply T.injective
    rw [map_zero]
    funext i; fin_cases i <;> assumption
  refine ⟨_,T (rep (some 0)) 0 / T (rep (some 0)) 1,div_ne_zero hn hd,?_⟩
  intro x
  have e : rep (some x) = x • rep none + rep (some 0) := by
    funext i; fin_cases i <;> simp [rep]
  change out (T (rep (some x))) = some (_ + _)
  rw [e,map_add,map_smul]
  simp [out,hc,hd,add_div]
  ring

end ProfiniteFibres.Line
