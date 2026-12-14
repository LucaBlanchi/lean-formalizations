module

public import AiMath.QuantumCube
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace AiMath.Quantum

/-- The NPN orbit of AND: one exceptional input and a constant value
elsewhere. This definition contains no query-complexity assertion. -/
def IsNeedle {Ω : Type*} (f : Ω→Bool) : Prop :=
  ∃p : Ω,∃b : Bool,f p= !b ∧∀x,x≠p→f x=b

 theorem isNeedle_iff_indicator {Ω : Type*} [DecidableEq Ω] (f : Ω→Bool) :
    IsNeedle f ↔∃p : Ω,∃b : Bool,∀x,f x=if x=p then !b else b := by
  constructor
  · rintro ⟨p,b,hp,hrest⟩
    exact ⟨p,b,fun x=>by by_cases h : x=p; subst x; simp [hp]; simp [h,hrest x h]⟩
  · rintro ⟨p,b,h⟩
    exact ⟨p,b,by simpa using h p,fun x hx=>by simpa [hx] using h x⟩

 theorem IsNeedle.complement {Ω : Type*} {f : Ω→Bool} (h : IsNeedle f) :
    IsNeedle (fun x=> !(f x)) := by
  obtain ⟨p,b,hp,hrest⟩ := h
  refine ⟨p,!b,?_,fun x hx=>?_⟩
  · simp [hp]
  · simp [hrest x hx]

 theorem isNeedle_complement_iff {Ω : Type*} (f : Ω→Bool) :
    IsNeedle (fun x=> !(f x))↔IsNeedle f := by
  constructor
  · intro h
    simpa using h.complement
  · exact IsNeedle.complement

 theorem isNeedle_equiv_iff {Ω Ω' : Type*} (e : Ω≃Ω') (f : Ω→Bool) :
    IsNeedle (fun y=>f (e.symm y))↔IsNeedle f := by
  constructor
  · rintro ⟨p,b,hp,hrest⟩
    refine ⟨e.symm p,b,hp,fun x hx=>?_⟩
    simpa using hrest (e x) (fun he=>hx (by simpa using congrArg e.symm he))
  · rintro ⟨p,b,hp,hrest⟩
    refine ⟨e p,b,by simpa using hp,fun y hy=>?_⟩
    exact hrest (e.symm y) (fun he=>hy (by simpa using congrArg e he))

/-- AGZ's elementary two-positive/two-negative witness lemma. -/
theorem not_isNeedle_of_two_each {Ω : Type*} (f : Ω→Bool)
    (x y u v : Ω) (hxy : x≠y) (huv : u≠v)
    (hx : f x=true) (hy : f y=true) (hu : f u=false) (hv : f v=false) :
    ¬IsNeedle f := by
  rintro ⟨p,b,hp,hrest⟩
  cases hb : b with
  | false =>
    have he (z : Ω) (hz : f z=true) : z=p := by
      by_contra hn
      have hh := hrest z hn
      simp [hb,hz] at hh
    exact hxy ((he x hx).trans (he y hy).symm)
  | true =>
    have he (z : Ω) (hz : f z=false) : z=p := by
      by_contra hn
      have hh := hrest z hn
      simp [hb,hz] at hh
    exact huv ((he u hu).trans (he v hv).symm)

/-- A coordinate face with one exceptional value, retaining the orientation
of its majority value rather than silently identifying AND with OR. -/
def FaceNeedle {n : ℕ} (f : Cube n→Bool) (i : Fin n) (b c : Bool) : Prop :=
  ∃p : Cube n,p i=b ∧∀x,x i=b→f x=if x=p then !c else c

 theorem faceNeedle_baselines_agree_at {n : ℕ} {f : Cube n→Bool}
    {i j : Fin n} {b d c e : Bool} (p r : Cube n)
    (hp : ∀x,x i=b→f x=if x=p then !c else c)
    (hr : ∀x,x j=d→f x=if x=r then !e else e)
    (x : Cube n) (hxi : x i=b) (hxj : x j=d) (hxp : x≠p) (hxr : x≠r) :
    c=e := by
  have h1 := hp x hxi
  have h2 := hr x hxj
  simpa only [if_neg hxp,if_neg hxr] using h1.symm.trans h2

#print axioms not_isNeedle_of_two_each
#print axioms isNeedle_equiv_iff
end AiMath.Quantum
