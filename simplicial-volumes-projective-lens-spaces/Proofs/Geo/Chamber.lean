module

public import Proofs.Geo.Sphere

/-! Contractions on a coordinate cover of the sphere. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ}

def prior (j : ℕ) (x : Pt) := ∃ i < j, x i ≠ 0
def middle (j : ℕ) (x : Pt) := prior j x ∨ (x j).re ≠ 0

def chamber (S : Pt → Prop) (p : Pt →ₗ[ℝ] ℝ) : Set (Sphere N) :=
  {x | S x.val ∨ 0 < p x.val}

structure Invariant (S : Pt → Prop) (y : Pt) : Prop where
  zero : ¬ S 0
  stable : ∀ x, S x → ∀ t : ℝ, 0 < t → ∀ r : ℝ, S (t • x + r • y)

lemma prior_inv (j : ℕ) (u : ℂ) : Invariant (prior j) (Pi.single j u) := by
  refine ⟨by simp [prior],?_⟩
  rintro x ⟨i,h,e⟩ t ht r
  exact ⟨i,h,by simp [h.ne,ht.ne',e]⟩

lemma middle_inv (j : ℕ) {u : ℂ} (h : u.re = 0) : Invariant (middle j) (Pi.single j u) := by
  refine ⟨by simp [middle,prior],?_⟩
  rintro x (a|a) t ht r
  · exact Or.inl ((prior_inv j u).stable x a t ht r)
  exact Or.inr (by simp [h,ht.ne',a])

variable {S : Pt → Prop} {p : Pt →ₗ[ℝ] ℝ} {y : Sphere N}

lemma chamber_open (h : IsOpen {x : Sphere N | S x.val}) (g : Continuous p) :
    IsOpen (chamber (N:=N) S p) :=
  h.union (isOpen_lt continuous_const (g.comp continuous_subtype_val))

lemma cone_property (e : Invariant S y.val) (v : 0 < p y.val)
    {x : Sphere N} (h : x ∈ chamber S p) (t : I) (s : ℝ) (hs : 0 < s) :
    let z := ((1-t.val) • x.val + t.val • y.val)
    S (s • z) ∨ 0 < p (s • z) := by
  dsimp only
  by_cases q : t.val = 1
  · right
    simp [q,mul_pos hs v]
  have l : 0 < 1-t.val := sub_pos.mpr (lt_of_le_of_ne t.property.2 q)
  rcases h with a|a
  · left
    rw [smul_add,smul_smul,smul_smul]
    exact e.stable _ a _ (mul_pos hs l) _
  right
  simp only [map_smul,map_add,smul_eq_mul]
  exact mul_pos hs (add_pos_of_pos_of_nonneg (mul_pos l a) (mul_nonneg t.property.1 v.le))

def toward (y : Sphere N) (t : I × Sphere N) : Pt :=
  (1-t.1.val) • t.2.val + t.1.val • y.val

lemma toward_nonzero (e : Invariant S y.val) (v : 0 < p y.val)
    {x : Sphere N} (h : x ∈ chamber S p) (t : I) : toward y (t,x) ≠ 0 := by
  intro q
  have g : S ((1:ℝ) • toward y (t,x)) ∨ 0 < p ((1:ℝ) • toward y (t,x)) :=
    cone_property e v h t 1 one_pos
  simp [q,e.zero] at g

def clamp (y : Sphere N) (w : Pt) : Sphere N :=
  if h : Fits N w ∧ w ≠ 0 then ⟨unit N w,unit_mem h.1 h.2⟩ else y

lemma clamp_val (y : Sphere N) {w : Pt} (h : Fits N w) (g : w ≠ 0) :
    (clamp y w).val = unit N w := by rw [clamp,dite_eq_left ⟨h,g⟩]

lemma clamp_self (y x : Sphere N) : clamp y x.val = x := by
  apply Subtype.ext
  rw [clamp_val _ x.property.1,unit_val]
  obtain ⟨i,_,e⟩ := exists_coord x
  exact fun q => e (congrFun q i)

def chamber_contraction (e : Invariant S y.val) (v : 0 < p y.val) :
    Contraction (chamber (N:=N) S p) where
  center := y
  mem := Or.inr v
  f t := clamp y (toward y t)
  cont := by
    have hc : Continuous (toward y) := by
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    have h : Set.MapsTo (toward y) (Set.univ ×ˢ chamber S p) {w | Fits N w ∧ w ≠ 0} :=
      fun z q => ⟨(z.2.property.1.smul _).add (y.property.1.smul _),toward_nonzero e v q.2 _⟩
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact ((unit_cont N).comp hc.continuousOn h).congr
      (fun z hz => clamp_val y (h hz).1 (h hz).2)
  into := by
    intro t x hx
    change S (clamp y (toward y (t,x))).val ∨ 0 < p (clamp y (toward y (t,x))).val
    have ht : Fits N (toward y (t,x)) := (x.property.1.smul _).add (y.property.1.smul _)
    have hn := toward_nonzero e v hx t
    rw [clamp_val y ht hn]
    exact cone_property e v hx t _ (inv_pos.mpr (Real.sqrt_pos.mpr (square_pos ht hn)))
  start x _ := by simp [toward,clamp_self]
  stop x _ := by simp [toward,clamp_self]

end CyclicBar.Geo
