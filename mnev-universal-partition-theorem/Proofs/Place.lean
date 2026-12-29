module

public import Proofs.Assembly
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public noncomputable section

namespace Mnev
open Filter Topology

inductive Side | A | B | C | D
  deriving DecidableEq

instance : Fintype Side where
  elems := {.A,.B,.C,.D}
  complete i := by cases i <;> simp

open Side

/-- Two ordered segments, specified by left endpoint and length. -/
structure Quad where
  x : ℝ
  u : ℝ
  g : ℝ
  h : ℝ
  gpos : 0 < g
  hpos : 0 < h
  left : x < u
  right : x + g < u + h

structure Scale where
  a : ℝ
  d : ℝ
  dpos : 0 < d
  dlt : d < a

def Quad.X (q : Quad) : Side → ℝ
  | A | B => 0
  | C => 1/q.g
  | D => 1/q.h

def Quad.Z (q : Quad) : Side → ℝ
  | A => 0
  | B => -1
  | C => q.x/q.g
  | D => q.u/q.h

def Quad.atPoint (q : Quad) (a t : ℝ) (s : Side) := dot (t * q.X s) (a + t*q.Z s)

def Quad.point (q : Quad) (a : Scale) (s : Side) := q.atPoint a.a a.d s

@[simp] lemma Quad.point_y (q : Quad) (a : Scale) (s : Side) : (q.point a s).y = 1 := rfl

lemma point_x (q : Quad) (a : Scale) (s : Side) : (q.point a s).x = 0 ↔ s = A ∨ s = B := by
  cases s <;> simp [Quad.point,Quad.atPoint,Quad.X,dot,a.dpos.ne',q.gpos.ne',q.hpos.ne']

abbrev Wing (J : Type) := Option (J × Side)

def liftW {J : Type} (q : J → Quad) (a : J → Scale) : Wing J → H
  | none => V
  | some (i,s) => (q i).point (a i) s

def height {J : Type} [Fintype J] (i : J) : ℕ := (Fintype.equivFin J i).val
def level {J : Type} [Fintype J] : Wing J → ℕ
  | none => Fintype.card J
  | some (i,_) => height i

lemma height_inj {J : Type} [Fintype J] : Function.Injective (height (J := J)) :=
  fun _ _ h => (Fintype.equivFin J).injective (Fin.ext h)

lemma height_lt {J : Type} [Fintype J] (i : J) : height i < Fintype.card J :=
  (Fintype.equivFin J i).isLt

lemma near (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (e : f 0 < g 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t < g t := (isOpen_lt hf hg).eventually_mem e

lemma scale_exists {J : Type} [Finite J] (q : Quad) (L : ℝ) (p : J → H)
    (hp : ∀ i, 0 < (p i).z) :
    ∃ c : Scale, (∀ s, Good L (q.point c s) ∧ 0 < (q.point c s).z) ∧
      ∀ i s, Sep (p i) (q.point c s) := by
  have sm : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, 2*a < (p i).z := by
    apply eventually_all.mpr
    intro i
    exact (eventually_lt_nhds (show 0 < (p i).z / 2 by linarith [hp i])).filter_mono
      nhdsWithin_le_nhds |>.mono (fun a h => by linarith)
  obtain ⟨a,ha,ha'⟩ := (sm.and (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin)).exists
  have valid : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s, Good L (q.atPoint a t s) ∧ 0 < (q.atPoint a t s).z := by
    apply eventually_all.mpr
    intro s
    have e : ∀ᶠ t : ℝ in 𝓝 0, 2*L*(t*q.X s) < a + t*q.Z s :=
      near (fun t => 2*L*(t*q.X s)) (fun t => a+t*q.Z s) (by fun_prop) (by fun_prop) (by simpa)
    have f : ∀ᶠ t : ℝ in 𝓝 0, 0 < a + t*q.Z s :=
      near (fun t => 0) (fun t => a+t*q.Z s) (by fun_prop) (by fun_prop) (by simpa)
    filter_upwards [e.filter_mono nhdsWithin_le_nhds, f.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h k l
    have c : 0 ≤ q.X s := by cases s <;> simp [Quad.X,q.gpos.le,q.hpos.le]
    exact ⟨⟨rfl,mul_nonneg (le_of_lt (show 0 < t from l)) c,k.le,h.le⟩,k⟩
  have separated : ∀ᶠ t : ℝ in 𝓝 0, ∀ i s, Sep (p i) (q.atPoint a t s) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro s
    have hh : ∀ᶠ t : ℝ in 𝓝 0, 2*(a+t*q.Z s) < (p i).z :=
      near (fun t => 2*(a+t*q.Z s)) (fun t => (p i).z) (by fun_prop) (by fun_prop) (by simpa using ha i)
    by_cases px : 0 < (p i).x
    · have h₁ : ∀ᶠ t : ℝ in 𝓝 0, 2*(t*q.X s) < (p i).x :=
        near (fun t => 2*(t*q.X s)) (fun t => (p i).x) (by fun_prop) (by fun_prop) (by simpa)
      have h₂ : ∀ᶠ t : ℝ in 𝓝 0, 2*(t*q.X s)*(p i).z < (p i).x*(a+t*q.Z s) :=
        near (fun t => 2*(t*q.X s)*(p i).z) (fun t => (p i).x*(a+t*q.Z s)) (by fun_prop) (by fun_prop)
          (by simpa using mul_pos px ha')
      filter_upwards [hh,h₁,h₂] with t e f g using ⟨e,fun _ => f,fun _ _ => g⟩
    filter_upwards [hh] with t e using ⟨e,fun h => (px h).elim,fun h => (px h).elim⟩
  obtain ⟨t,⟨ht,ht'⟩,k,e⟩ := ((valid.and (separated.filter_mono nhdsWithin_le_nhds)).and
    ((eventually_lt_nhds ha').filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) |>.and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin))).exists
  exact ⟨⟨a,t,e,k⟩,ht,ht'⟩

lemma draw {J B₀ : Type} [Fintype J] [LinearOrder B₀] (q : J → Quad)
    {x : B₀ → ℝ} {L : ℝ} (h : StrictMono x) (lo : ∀ b, 0 ≤ x b) (hi : ∀ b, x b ≤ L) :
    ∃ a : J → Scale, Drawing level x (liftW q a) L := by
  classical
  have stage (k : ℕ) : ∃ a : J → Scale,
      (∀ i, height i < k → ∀ s, Good L ((q i).point (a i) s) ∧ 0 < ((q i).point (a i) s).z) ∧
      (∀ i j, height i < height j → height j < k →
        ∀ s t, Sep ((q i).point (a i) s) ((q j).point (a j) t)) := by
    induction k with
    | zero => exact ⟨fun _ => ⟨2,1,by norm_num,by norm_num⟩,by simp⟩
    | succ k ih =>
      obtain ⟨a,va,sa⟩ := ih
      let F := {i : J // height i < k} × Side
      let p (f : F) := (q f.1.val).point (a f.1.val) f.2
      choose c vc sc using fun j => scale_exists (q j) L p (fun f => (va _ f.1.property f.2).2)
      refine ⟨fun j => if height j = k then c j else a j,?_,?_⟩
      · intro i e
        dsimp only
        split
        · exact vc i
        · exact va i (by omega)
      · intro i j ij e s t
        dsimp only
        rw [ite_eq_right (show height i ≠ k by omega)]
        split
        · exact sc j (⟨i,by omega⟩,s) t
        · exact sa i j ij (by omega) s t
  obtain ⟨a,va,sa⟩ := stage (Fintype.card J)
  refine ⟨a,h,lo,hi,?_,?_⟩
  · rintro (_|⟨i,s⟩)
    · exact ⟨rfl,le_rfl,le_rfl,by simp [liftW,V]⟩
    exact (va i (height_lt i) s).1
  · rintro (_|⟨i,s⟩) (_|⟨j,t⟩) e
    · exact False.elim (lt_irrefl _ e)
    · exact False.elim (lt_asymm e (height_lt j))
    · have a' := va i (height_lt i) s
      exact ⟨by simpa [liftW,V] using a'.2,by simp [liftW,V],by simp [liftW,V]⟩
    exact sa i j e (height_lt j) s t

end Mnev
