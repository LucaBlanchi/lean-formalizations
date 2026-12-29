module

public import Proofs.Fibres
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EhrhartCaps.Cross
open Filter Set
variable {ι : Type} [Fintype ι] {a b : ℕ} {c : Cone} (S : Cross a c ι)

def raised (b : ℕ) (h : ℝ) : Set (Option ι → ℝ) :=
  {x | 0 ≤ x none ∧ x ∘ some ∈ S.sect (h-b*x none)}

theorem raised_add {h t : ℝ} {y z : Option ι → ℝ} (hy : y ∈ S.raised b h) (hz : z ∈ S.raised b t) :
    y+z ∈ S.raised b (h+t) := by
  refine ⟨add_nonneg hy.1 hz.1,?_⟩
  rw [Pi.add_apply,show h+t-b*(y none+z none) = (h-b*y none)+(t-b*z none) by ring]
  exact S.add hy.2 hz.2

theorem raised_scale {h u : ℝ} {y : Option ι → ℝ} (hu : 0 ≤ u) (hy : y ∈ S.raised b h) :
    u • y ∈ S.raised b (u*h) := by
  refine ⟨mul_nonneg hu hy.1,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,show u*h-b*(u*y none)=u*(h-b*y none) by ring]
  exact S.scale hu hy.2

theorem raised_convex (b : ℕ) (h : ℝ) : Convex ℝ (S.raised b h) := by
  intro x hx y hy u v hu hv he
  simpa only [←add_mul,he,one_mul] using S.raised_add (S.raised_scale hu hx) (S.raised_scale hv hy)

theorem raised_poly (ha : 0 < a) (hb : 0 < b) (hd : b ∣ a^2) :
    Polytope (S.raised b (a^2)) 1 := by
  let N := (a:ℝ)^2
  have hn : 0 < N := by unfold N; positivity
  have hb' : (0:ℝ)<b := by positivity
  let A := push (N/b) (0:ι → ℝ)
  let B := push 0 '' S.sect N
  have ha' : A ∈ S.raised b N := by
    refine ⟨(div_pos hn hb').le,?_⟩
    rw [show A none = N/b by rfl,mul_div_cancel₀ _ hb'.ne',sub_self,S.zero]
    exact rfl
  have hb'' : B ⊆ S.raised b N := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨le_rfl,by rw [push_none,mul_zero,sub_zero]; exact hx⟩
  have eq : S.raised b N = convexHull ℝ ({A} ∪ B) := by
    refine Subset.antisymm ?_ (convexHull_min (union_subset (singleton_subset_iff.mpr ha') hb'')
      (S.raised_convex _ _))
    intro x hx
    have e : A ∈ convexHull ℝ ({A} ∪ B) := subset_convexHull _ _ (Or.inl rfl)
    rcases (S.nn hx.2).eq_or_lt with hz|hz
    · have h : x ∘ some = 0 := by
        have h0 := hx.2
        rw [←hz,S.zero] at h0
        exact h0
      have ex : x = A := by
        ext i
        cases i with
        | none =>
          change x none = N/b
          rw [eq_div_iff hb'.ne']; linarith
        | some i => exact congrFun h i
      rwa [ex]
    · let u := b*x none/N
      let v := (N-b*x none)/N
      have hu : 0 ≤ u := div_nonneg (mul_nonneg hb'.le hx.1) hn.le
      have hv : 0 < v := div_pos hz hn
      have he : u+v=1 := by unfold u v;field_simp;ring
      let y := v⁻¹ • (x ∘ some)
      have hy : y ∈ S.sect N := by
        have e' : v⁻¹*(N-b*x none) = N := by unfold v;field_simp
        rw [←e']
        exact S.scale (inv_nonneg.mpr hv.le) hx.2
      have hh : push 0 y ∈ convexHull ℝ ({A} ∪ B) := subset_convexHull _ _ (.inr ⟨y,hy,rfl⟩)
      have ex : u • A + v • push 0 y = x := by
        ext i
        cases i with
        | none =>
          simp [u,A]
          field_simp
        | some i =>
          simp [A,y,hv.ne']
      exact ex ▸ convex_convexHull ℝ _ e hh hu hv.le he
  rw [eq]
  refine Polytope.hull_union (.single _ ?_) (push_poly _ ⟨0,by simp⟩ S.poly)
  rw [Nat.cast_one,one_smul]
  refine grid_push ⟨↑(a^2/b),?_⟩ Grid.zero
  rw [Int.cast_natCast,Nat.cast_div_charZero hd,Nat.cast_pow]

theorem raised_count (hb : 0 < b) (n : ℕ) :
    (lattice (S.raised b n)).Finite ∧ (lattice (S.raised b n)).ncard =
      ∑ i ∈ Finset.range (n/b+1), c.slice a (n-b*i) := by
  apply count_fibres _ _ (fun i : ℕ => (i:ℝ)) (fun i => lattice (S.sect (n-b*i:ℕ)))
    _ Nat.cast_injective (fun i _ => S.cnt _)
  intro x
  constructor
  · rintro ⟨hx,h0,hy⟩
    obtain ⟨z,hz⟩ := hx none
    have hzn : 0 ≤ z := by rw [hz] at h0;exact_mod_cast h0
    lift z to ℕ using hzn
    rw [Int.cast_natCast] at hz
    rw [hz] at hy
    have le : b*z ≤ n := by exact_mod_cast sub_nonneg.mp (S.nn hy)
    exact ⟨z,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hb).mpr (by rwa [mul_comm]))),
      hz,fun i => hx (some i),by rwa [Nat.cast_sub le,Nat.cast_mul]⟩
  · rintro ⟨i,hi,e,hg,hy⟩
    have le : b*i ≤ n := by
      rw [mul_comm,←Nat.le_div_iff_mul_le hb]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine ⟨?_,by rw [e];positivity,?_⟩
    · rintro (_|j)
      · exact ⟨i,by simpa using e⟩
      · exact hg j
    · rwa [Nat.cast_sub le,Nat.cast_mul,←e] at hy

noncomputable def extend (ha : 0 < a) (heavy : Bool) :
    Cross a (.extend heavy c) (Option ι) :=
  let b := weight a heavy
  have hb : 0 < b := by cases heavy <;> simp [b,weight,ha]
  have hb' : (0:ℝ) < b := by positivity
  { dim := by simp [S.dim,Cone.rank]
    sect := S.raised b
    strict := fun h => {x | 0 < x none ∧ x ∘ some ∈ S.strict (h-b*x none)}
    nn := fun hy => le_trans (mul_nonneg hb'.le hy.1) (sub_nonneg.mp (S.nn hy.2))
    zero := by
      ext x
      constructor
      · rintro ⟨hx,h⟩
        have e : x none = 0 := by nlinarith [S.nn h]
        rw [e,mul_zero,sub_zero,S.zero] at h
        have h' : x ∘ some = 0 := h
        exact funext fun i => by cases i with
          | none => exact e
          | some i => exact congrFun h' i
      · rintro rfl
        exact ⟨le_rfl,by rw [Pi.zero_apply,mul_zero,sub_zero,S.zero]; exact rfl⟩
    add := S.raised_add
    scale := S.raised_scale
    poly := S.raised_poly ha hb (by cases heavy <;> simp [b,weight,sq])
    cnt := S.raised_count hb
    incl := fun h => ⟨h.1.le,S.incl h.2⟩
    ray := by
      rintro h y ⟨hy,hs⟩ t z
      filter_upwards [affine_eventually _ (z none) hy,S.ray hs (t-b*z none) (z ∘ some)] with u h1 h2
      refine ⟨h1,?_⟩
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        show t+u*h-b*(z none+u*y none) = (t-b*z none)+u*(h-b*y none) by ring]
      exact h2
    axis := by
      obtain ⟨w,hw,_,h⟩ := S.axis
      refine ⟨push 1 w,grid_push ⟨1,by simp⟩ hw,fun _ => ⟨none,rfl⟩,?_⟩
      filter_upwards [(tendsto_atTop_add_const_left _ (-(b:ℝ)) tendsto_id).eventually h] with x hx
      exact ⟨one_pos,by rw [push_none,mul_one,sub_eq_neg_add];exact hx⟩ }

end EhrhartCaps.Cross
