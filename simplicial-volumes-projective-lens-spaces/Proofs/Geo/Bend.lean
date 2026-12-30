module

public import Proofs.Geo.Wedge

/-! A cone bending into the interior of a sector, also for a half-turn. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

def endPt (q : 2*j+1 < N) : Sphere N := tip (by omega : 2*j < N)
def midPt (r : ℕ) (q : 2*j+1 < N) : Sphere N :=
  pole (by omega : 2*j < N) (u:=ray r (1/2)) (ray_norm _ _) (.inl q)

def bend (r : ℕ) (q : 2*j+1 < N) (z : I × Sphere N) : Pt :=
  toward (endPt q) z + (z.1.val * (1-z.1.val) * ‖z.2.val j‖) • (midPt r q).val

section
variable (q : 2*j+1 < N)
omit [NeZero r] in
lemma bend_fits (z : I × Sphere N) : Fits N (bend r q z) :=
  ((z.2.property.1.smul _).add ((endPt q).property.1.smul _)).add ((midPt r q).property.1.smul _)

omit [NeZero r] in
lemma bend_cont (r : ℕ) : Continuous (bend r q) := by
  apply Continuous.add
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have f : Continuous (fun z : I × Sphere N => z.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  exact (((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul f.norm).smul
      continuous_const

omit [NeZero r] in
lemma bend_val (x : Sphere N) (s : I) : bend r q (s,x) j =
    (1-s.val) • x.val j + s.val • (1:ℂ) +
    (s.val * (1-s.val) * ‖x.val j‖) • ray r (1/2) := by
  simp [bend,toward,endPt,midPt,tip,pole]

omit [NeZero r] in
lemma bend_zero (x : Sphere N) : bend r q (0,x) = x.val := by simp [bend,toward]

omit [NeZero r] in
lemma bend_one (x : Sphere N) : bend r q (1,x) = (endPt q).val := by simp [bend,toward]

lemma bend_nonzero (s : I) {x : Sphere N} (t : x ∈ Fan N j r) : bend r q (s,x) ≠ 0 := by
  have aux (y : Sphere N) : y.val ≠ 0 := by
    obtain ⟨i,_,e⟩ := exists_coord y
    exact fun z => e (congrFun z _)
  rcases s.property.1.eq_or_lt with a|a
  · rw [show s=0 from Subtype.ext a.symm,bend_zero];exact aux x
  rcases s.property.2.eq_or_lt with b|b
  · rw [show s=1 from Subtype.ext b,bend_one];exact aux _
  intro e
  have eq := congrFun e j
  rw [bend_val,Pi.zero_apply] at eq
  by_cases z : x.val j = 0
  · simp [z,a.ne'] at eq
  have h₁ : 0 ≤ (x.val j).im := by simpa using t.2 0 (Nat.pos_of_ne_zero (NeZero.ne r))
  have h₂ : 0 < (s.val * (1-s.val) * ‖x.val j‖) * (ray r (1/2)).im :=
    mul_pos (mul_pos (mul_pos a (sub_pos.mpr b)) (norm_pos_iff.mpr z)) ray_mid
  have w := congrArg Complex.im eq
  simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,Complex.one_im,Complex.zero_im,
    mul_zero,add_zero] at w
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr b).le h₁) h₂).ne' w

lemma end_fan : endPt q ∈ Fan N j r := by
  refine ⟨(tip_in _).1,?_⟩
  have w := wedge_ray (r:=r) (s:=0) le_rfl zero_le_one
  simpa [endPt,tip,pole] using w

lemma bend_fan (s : I) {x : Sphere N} (t : x ∈ Fan N j r) :
    clamp (endPt q) (bend r q (s,x)) ∈ Fan N j r := by
  have e := clamp_val (endPt q) (bend_fits q _) (bend_nonzero q s t)
  constructor
  · intro i p
    have u := t.1 i p
    rw [e]
    simp [unit,bend,toward,midPt,endPt,tip,pole,u,show i ≠ j by omega]
  rw [e,unit,Pi.smul_apply,bend_val]
  have z := s.property.1
  have w := sub_nonneg.mpr s.property.2
  have a : Wedge r 1 := by simpa using wedge_ray (r:=r) (s:=0) le_rfl zero_le_one
  exact (((t.2.smul w).add (a.smul z)).add
    ((wedge_ray (s:=1/2) (by norm_num) (by norm_num)).smul
      (mul_nonneg (mul_nonneg z w) (norm_nonneg _)))).smul (inv_nonneg.mpr (Real.sqrt_nonneg _))

end
def bent (r : ℕ) [NeZero r] (q : 2*j+1 < N) : Contraction (Fan N j r) where
  center := endPt q
  mem := end_fan q
  f z := clamp (endPt q) (bend r q z)
  cont := by
    have hc := bend_cont q r
    have h : Set.MapsTo (bend r q) (Set.univ ×ˢ Fan N j r) {w | Fits N w ∧ w ≠ 0} :=
      fun z p => ⟨bend_fits q z,bend_nonzero q _ p.2⟩
    rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    exact ((unit_cont N).comp hc.continuousOn h).congr
      (fun z hz => clamp_val _ (h hz).1 (h hz).2)
  into s _ t := bend_fan q s t
  start x _ := by rw [bend_zero,clamp_self]
  stop x _ := by rw [bend_one,clamp_self]

end CyclicBar.Geo
