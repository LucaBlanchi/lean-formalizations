module

public import Proofs.Geo.Rotate

/-! Suspending a cycle at the positive real endpoint of a new axis. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def North (N j : ℕ) := chamber (N:=N) (prior j) (realAt j)

theorem first_north : First N j ⊆ North N j := fun _ h => Or.inl (first_live h)

def tip (q : 2*j < N) : Sphere N := pole q (u:=1) (by simp) (Or.inr (by simp))

def apex (q : 2*j < N) : Contraction (North N j) :=
  chamber_contraction (y:=tip q) (prior_inv j 1)
    (by change 0 < ((Pi.single j (1:ℂ) : Pt) j).re;simp)

theorem apex_bd (q : 2*j < N) (t : Inside (First N j) c) (e : Cycle c) :
    bd ((apex q).cone c) = c := by
  cases n with
  | zero => exact (apex q).bd_cone_zero (inside_mono t first_north)
  | succ n =>
    change bd c = 0 at e
    rw [(apex q).bd_cone (inside_mono t first_north),e,map_zero,sub_zero]

def Meridian (N j : ℕ) : Set (Sphere N) :=
  {x | x ∈ First N (j+1) ∧ ∃ t : ℝ, 0 ≤ t ∧ x.val j = t}

lemma tip_in (q : 2*j < N) : tip q ∈ Meridian N j := by
  refine ⟨?_,1,zero_le_one,?_⟩
  · intro i p;change (Pi.single j (1:ℂ) : Pt) i = 0;simp [show i ≠ j by omega]
  change (Pi.single j (1:ℂ) : Pt) j = _
  simp

lemma apex_meridian (q : 2*j < N) (x : Sphere N) (t : x ∈ First N j) (s : I) :
    (apex q).f (s,x) ∈ Meridian N j := by
  change clamp (tip q) (toward (tip q) (s,x)) ∈ Meridian N j
  have ht := (x.property.1.smul (1-s.val)).add ((tip q).property.1.smul s.val)
  have hn := toward_nonzero (y:=tip q) (p:=realAt j) (prior_inv j 1)
    (by change 0 < ((Pi.single j (1:ℂ) : Pt) j).re;simp) (first_north t) s
  have e := clamp_val (w:=toward (tip q) (s,x)) (tip q) ht hn
  let w := (Real.sqrt (square N (toward (tip q) (s,x))))⁻¹
  change _ ∧ ∃ z : ℝ, 0 ≤ z ∧ _ = _
  constructor
  · intro i p
    rw [e]
    change w • ((1-s.val) • x.val i + s.val • (tip q).val i) = 0
    rw [t _ (by omega),(tip_in q).1 _ p,smul_zero,smul_zero,zero_add,smul_zero]
  refine ⟨w*s.val,mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) s.property.1,?_⟩
  rw [e]
  change w • ((1-s.val) • x.val j + s.val • ((Pi.single j (1:ℂ) : Pt) j)) = _
  simp [t _ le_rfl,Complex.real_smul]

lemma apex_support (q : 2*j < N) (t : Inside (First N j) c) :
    Inside (Meridian N j) ((apex q).cone c) := by
  refine t.map (f:=(apex q).cone) fun x hx => ?_
  rw [(apex q).cone_cell x (fun u => first_north (hx u))]
  apply carries_cell
  intro z
  cases n with
  | zero => exact tip_in q
  | succ n =>
    obtain ⟨⟨s,w⟩,rfl⟩ := join_surj (n+1) z
    exact ((apex q).run_raise x (fun u => first_north (hx u)) s w).symm ▸ apex_meridian q _ (hx w) s

lemma inside_shift {U V : Set (Sphere N)} (a : ZMod (2*r))
    (p : Set.MapsTo (turn h a) U V) (t : Inside U c) : Inside V (shift h a c) := by
  refine t.map (f:=push (turn h a)) fun x hx => ?_
  rw [push_cell]
  exact carries_cell (fun z => p (hx z))

lemma half_turn (h : Allowed N r) (x : Sphere N) (i : ℕ) :
    (turn h (r : ZMod (2*r)) x).val i = -x.val i := by rw [turn_val,phase_half,neg_one_mul]

lemma north_flip (h : Allowed N r) :
    Set.MapsTo (turn h (r : ZMod (2*r))) (North N j) (chamber (prior j) (-realAt j)) := by
  rintro x (⟨i,p,e⟩|v)
  · exact Or.inl ⟨i,p,by rw [half_turn];exact neg_ne_zero.mpr e⟩
  right
  change 0 < -((turn h (r : ZMod (2*r)) x).val j).re
  rw [half_turn,Complex.neg_re,neg_neg]
  exact v

lemma Stage.half (z : Stage (Live N j) c) (q : 2*j < N)
    (t : Inside (First N j) c) (inv : shift h (r : ZMod (2*r)) c = c) :
    let a := (apex q).cone c
    Stage (Half N j) (a - shift h (r : ZMod (2*r)) a) := by
  let a := (apex q).cone c
  have s : Inside (North N j) a := (apex q).inside_cone (inside_mono t first_north)
  have b : bd a = c := apex_bd q t z.basis.2.1
  apply Stage.real (a:=a) _ q s (inside_shift _ (north_flip h) s)
  · rw [bd_shift,b,inv]
  rwa [b]

end CyclicBar.Geo
