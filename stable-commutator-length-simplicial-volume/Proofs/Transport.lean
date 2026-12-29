module
public import Proofs.Length
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

def normal (f : U) := f * tr (-(⌊act f 0⌋:ℝ))
theorem central_tr (n : ℤ) (g : U) : Commute (tr (-(n:ℝ))) g := by
  apply ext
  intro x
  rw [mul_act,mul_act,tr_act,tr_act,add_comm _ x,add_comm _ (act g x),← Int.cast_neg,act_add]

theorem normal_comm (a b : U) : ⁅normal a,normal b⁆ = ⁅a,b⁆ := by
  apply isolated <;> unfold normal
  · rw [inv_mul_cancel_left];exact central_tr _ _
  · rw [inv_mul_cancel_left];exact (central_tr _ _).symm

theorem normal_bound (a : U) : |act (normal a) 0| ≤ 1 := by
  unfold normal
  rw [(central_tr _ a).symm.eq,mul_act,tr_act,neg_add_eq_sub]
  exact (abs_of_nonneg (Int.fract_nonneg (act a 0))).le.trans (Int.fract_lt_one _).le

variable {X : Type}

def Tame (f : X → U) := ∀ x, |act (f x) 0| ≤ 1

theorem finite_witnesses {n : ℕ} (f : X → U) (h : ∀ x, Cost n (f x)) :
    ∃ S : Set (X → U), S.Finite ∧ (∀ g ∈ S, Tame g) ∧
      ∀ H : Subgroup (X → U), S ⊆ H → ∃ w : H, (w : X → U)=f ∧ Cost n w := by
  induction n generalizing f with
  | zero =>
    exact ⟨∅,finite_empty,by simp,fun _ _ => ⟨1,(funext fun x => (show f x=1 from h x).symm),rfl⟩⟩
  | succ n ih =>
    simp only [Cost] at h
    choose p q g e hg using h
    obtain ⟨S,hs,hl,hH⟩ := ih g hg
    let a (x : X) := normal (p x)
    let b (x : X) := normal (q x)
    refine ⟨insert a (insert b S),(hs.insert _).insert _,?_,?_⟩
    · intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl|hu
      · exact fun x => normal_bound (p x)
      rcases Set.mem_insert_iff.mp hu with rfl|hu
      · exact fun x => normal_bound (q x)
      exact hl u hu
    intro H hsub
    let A : H := ⟨a,hsub (by simp)⟩
    let B : H := ⟨b,hsub (by simp)⟩
    obtain ⟨w,hw,hc⟩ := hH H (fun x hx => hsub (by simp [hx]))
    refine ⟨⁅A,B⁆*w,?_,A,B,w,rfl,hc⟩
    funext x
    change ⁅normal (p x),normal (q x)⁆ * (w : X → U) x=f x
    rw [normal_comm,hw,e]

def budget (y : ℝ) := ⌊y⌋₊+1+4

theorem simultaneous {I : Type} [Countable I] (F : I → X → U) (r : I → ℝ)
    (hu : ∀ i x, |act (F i x) 0| ≤ 2*r i) :
    ∃ H : Subgroup (X → U), H.FG ∧ ∀ i, ∃ w : H, (w : X → U) = F i ∧ Cost (budget (r i)) w := by
  have hc (i : I) (x : X) : Cost (budget (r i)) (F i x) := by
    apply cost_upper;push_cast;linarith [hu i x,Nat.lt_floor_add_one (r i)]
  choose S hs hl he using fun i => finite_witnesses (F i) (hc i)
  obtain ⟨H,hH,hsub⟩ := bounded_subgroup X (⋃ i, S i) (countable_iUnion fun i => (hs i).countable)
    (fun f hf => by obtain ⟨i,hi⟩ := mem_iUnion.mp hf;exact ⟨1,by simpa using (show ∀ x, _ from hl i f hi)⟩)
  exact ⟨H,hH,fun i => he i H ((subset_iUnion S i).trans hsub)⟩

theorem sharp_rotations (t : ℝ) : scl (tr t) = |t|/2 := by
  apply sandwich
  · intro n k h
    rw [tr_pow] at h
    have hc := cost_lower h 0
    rw [tr_act,add_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hc
    linarith
  · intro n
    refine ⟨budget (n*(|t|/2)),?_,?_⟩
    · apply cost_upper
      rw [tr_pow,tr_act,add_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast;linarith [Nat.lt_floor_add_one (n*(|t|/2))]
    unfold budget;push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ n*(|t|/2))]

theorem transport {E : Type} [Group E] [Countable E] (φ : E →* (X → U)) (r : E → ℝ)
    (hin : Injective φ)
    (hu : ∀ e n x, |act (φ e x ^ (n:ℕ)) 0| ≤ 2*(n*r e))
    (hl : ∀ e, ∃ x, φ e x = tr (2*r e)) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (ι : E →* G), Injective ι ∧
      ∀ e, scl (ι e) = r e := by
  obtain ⟨H,hfg,hH⟩ := simultaneous (fun i : E × ℕ => φ i.1 ^ i.2)
    (fun i => i.2 * r i.1) (fun i x => hu i.1 i.2 x)
  have incl (e : E) : φ e ∈ H := by
    obtain ⟨w,hw,_⟩ := hH (e,1)
    simpa using (show φ e ^ 1 ∈ H from hw ▸ w.property)
  let ι := φ.codRestrict H incl
  refine ⟨H,inferInstance,(Group.fg_iff_subgroup_fg _).mpr hfg,ι,
    fun _ _ h => hin (congrArg H.subtype h),?_⟩
  intro e
  obtain ⟨x,hx⟩ := hl e
  have hr : 0 ≤ r e := by
    have he := (abs_nonneg _).trans (hu e 1 x)
    simpa using he
  apply sandwich
  · intro n k h
    let ev : H →* U := { toFun := fun f => f.val x, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hh := h.map ev
    rw [map_pow,show ev (ι e)=tr (2*r e) from hx,tr_pow] at hh
    have hc := cost_lower hh 0
    rw [tr_act,add_zero,sub_zero,abs_of_nonneg (by positivity)] at hc
    linarith
  · intro n
    obtain ⟨w,hw,hc⟩ := hH (e,n)
    have he : w=ι e ^ n := Subtype.ext hw
    rw [he] at hc
    refine ⟨_,hc,?_⟩
    dsimp [budget];push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ n*r e)]

end DiagonalAmalgam.Rot
end
