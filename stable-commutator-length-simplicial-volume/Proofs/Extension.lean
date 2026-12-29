module
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
variable {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]

/-- Algebraic factorization, even when the map A is not onto. -/
theorem factor (A : X →ₗ[ℝ] E) (p : X →ₗ[ℝ] ℝ)
    (ker : ∀ x, A x = 0 → p x = 0) : ∃ f : E →ₗ[ℝ] ℝ, ∀ x, f (A x) = p x := by
  choose s hs using (fun y : A.range => show ∃ x, A x = (y : E) from y.property)
  have he {x y : X} (h : A x = A y) : p x = p y :=
    sub_eq_zero.mp (by rw [← map_sub]; exact ker _ (by rw [map_sub,h,sub_self]))
  let q : A.range →ₗ[ℝ] ℝ :=
    { toFun := fun y => p (s y)
      map_add' := by
        intro a b
        rw [← map_add]
        apply he
        simp [hs]
      map_smul' := by
        intro c a
        simp only [RingHom.id_apply,← map_smul]
        apply he
        simp [hs] }
  obtain ⟨f,h⟩ := q.exists_extend
  refine ⟨f, fun x => ?_⟩
  have hf := DFunLike.congr_fun h (A.rangeRestrict x)
  exact hf.trans (he (hs _))

/-- The subspace on which a family of functionals is uniformly bounded. -/
def finitePart (S : Set (E →ₗ[ℝ] ℝ)) : Submodule ℝ E where
  carrier := {x | ∃ b : ℝ, ∀ p ∈ S, |p x| ≤ b}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨b+c,fun p hp => ?_⟩
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (hb p hp) (hc p hp))
  smul_mem' := by
    rintro c x ⟨b,hb⟩
    refine ⟨|c| * b,fun p hp => ?_⟩
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb p hp) (abs_nonneg _)

def gauge (S : Set (E →ₗ[ℝ] ℝ)) (x : finitePart S) : ℝ :=
  sSup ((fun p : E →ₗ[ℝ] ℝ => |p x|) '' S)

variable {S : Set (E →ₗ[ℝ] ℝ)}

theorem le_gauge (x : finitePart S) {p} (hp : p ∈ S) : |p (x : E)| ≤ gauge S x := by
  obtain ⟨b,hb⟩ := x.property
  exact le_csSup ⟨b,by rintro _ ⟨p,hp,rfl⟩; exact hb p hp⟩ (Set.mem_image_of_mem _ hp)

theorem gauge_le (ne : S.Nonempty) (x : finitePart S) {b : ℝ}
    (h : ∀ p ∈ S, |p (x : E)| ≤ b) : gauge S x ≤ b :=
  csSup_le (ne.image _) (by rintro _ ⟨p,hp,rfl⟩; exact h p hp)

theorem gauge_scale (ne : S.Nonempty) (c : ℝ) (hc : 0 < c) (x : finitePart S) :
    gauge S (c • x) = c * gauge S x := by
  apply le_antisymm
  · apply gauge_le ne
    intro p hp
    simp only [Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,abs_mul,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (le_gauge x hp) hc.le
  · rw [mul_comm,← le_div_iff₀ hc]
    apply gauge_le ne
    intro p hp
    rw [le_div_iff₀ hc,mul_comm]
    simpa [abs_mul,abs_of_pos hc] using le_gauge (c • x) hp

theorem gauge_add (ne : S.Nonempty) (x y : finitePart S) :
    gauge S (x+y) ≤ gauge S x + gauge S y := by
  apply gauge_le ne
  intro p hp
  simp only [Submodule.coe_add,map_add]
  exact (abs_add_le _ _).trans (add_le_add (le_gauge x hp) (le_gauge y hp))

theorem gauge_neg (ne : S.Nonempty) (x : finitePart S) :
    gauge S (-x) ≤ gauge S x := by
  apply gauge_le ne
  intro p hp
  simpa using le_gauge x hp

/-- Extend prescribed values while respecting every absolute bound common to S.
Only combinations of the prescribed vectors are tested. -/
theorem extend (ne : S.Nonempty) (A : X →ₗ[ℝ] E) (p : X →ₗ[ℝ] ℝ)
    (dom : ∀ x b, (∀ f ∈ S, |f (A x)| ≤ b) → |p x| ≤ b) :
    ∃ q : E →ₗ[ℝ] ℝ, (∀ x, q (A x) = p x) ∧
      ∀ y b, (∀ f ∈ S, |f y| ≤ b) → |q y| ≤ b := by
  obtain ⟨f,hf⟩ := factor A p (by
    intro x h
    exact abs_nonpos_iff.mp (dom x 0 (by simp [h])))
  let B := finitePart S
  let T := A.range.comap B.subtype
  let t := (f.comp B.subtype).comp T.subtype
  have ht (x : T) : t x ≤ gauge S (x : B) := by
    obtain ⟨a,ha⟩ := x.property
    change f (B.subtype ↑x) ≤ _
    rw [← ha,hf]
    refine (le_abs_self _).trans (dom _ _ ?_)
    intro g hg
    rw [ha]
    exact le_gauge _ hg
  obtain ⟨u,hu,ub⟩ := exists_extension_of_le_sublinear ⟨T,t⟩ (gauge S)
    (gauge_scale ne) (gauge_add ne) ht
  have hmatch (x : X) (y : B) (h : A x = (y : E)) : u y = p x := by
    have e : u y = f (y : E) := hu ⟨y, x, h⟩
    rw [e,← h,hf]
  obtain ⟨q,hq⟩ := factor (A.coprod B.subtype) (p.coprod u) (by
    rintro ⟨x,y⟩ h
    change A x + (y : E) = 0 at h
    have he := hmatch x (-y) (eq_neg_of_add_eq_zero_left h)
    change p x + u y = 0
    rw [← he,map_neg,neg_add_cancel])
  refine ⟨q,fun x => by simpa using hq (x,0),?_⟩
  intro y b h
  let z : B := ⟨y,b,h⟩
  have he : q y = u z := by simpa [z] using hq (0,z)
  have hz : gauge S z ≤ b := gauge_le ne _ h
  rw [he,abs_le]
  refine ⟨?_,(ub z).trans hz⟩
  have hu' := (ub (-z)).trans ((gauge_neg ne z).trans hz)
  rw [map_neg] at hu'
  linarith

end DiagonalAmalgam
