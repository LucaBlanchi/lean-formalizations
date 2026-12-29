module
public import Proofs.Defect
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

open Two

theorem binary_transport {X E : Type} [Group E] [Countable E]
    (φ : E →* (X → U)) (r : E → ℝ)
    (hin : Injective φ)
    (hu : ∀ e n x, |act (φ e x ^ (n:ℕ)) 0| ≤ 2*(n*r e))
    (hl : ∀ e, ∃ x, φ e x = tr (2*r e)) :
    ∃ (G : Type) (_ : Group G), Binary G ∧ ∃ ι : E →* G, Injective ι ∧
      ∀ e, scl (ι e) = r e := by
  let F (i : E × ℕ) := φ i.1 ^ i.2
  let t (i : E × ℕ) := i.2 * r i.1
  have hc (i : E × ℕ) (x : X) : Cost (budget (t i)) (F i x) := by
    apply cost_upper
    have hh : |act (F i x) 0| ≤ 2*t i := hu _ _ _
    push_cast;linarith [Nat.lt_floor_add_one (t i)]
  choose A ha ht he using fun i => finite_witnesses (F i) (hc i)
  obtain ⟨S,hS,hsub,hq⟩ := lift_many (⋃ i, A i) (countable_iUnion fun i => (ha i).countable)
    (fun f hf => by obtain ⟨i,hi⟩ := mem_iUnion.mp hf;exact ht i f hi)
  let H := S.comap diag
  have Hc (i : E × ℕ) := he i H (fun f hf => hsub _ (mem_iUnion.mpr ⟨i,hf⟩))
  have incl (e : E) : φ e ∈ H := by
    obtain ⟨w,hw,_⟩ := Hc (e,1)
    simpa [F] using (show F (e,1) ∈ H from hw ▸ w.property)
  let J := (diag.comp H.subtype).codRestrict S (fun w => w.property)
  let ι := J.comp (φ.codRestrict H incl)
  refine ⟨S,inferInstance,hS,ι,fun _ _ h => hin (diag_inj (congrArg S.subtype h)),?_⟩
  intro e
  obtain ⟨x,hx⟩ := hl e
  obtain ⟨q,hqm,eq⟩ := hq x
  have hr : 0 ≤ r e := by
    have hr' := (abs_nonneg _).trans (hu e 1 x)
    simpa using hr'
  apply sandwich
  · intro n k h
    have e1 : q (atom (ι e)) = 2*r e := by
      rw [eq _ (φ e) rfl,hx];exact CircleDeg1Lift.translationNumber_translate _
    have h1 := lower_dual hqm h
    rw [← zpow_natCast,hqm.power,e1,Int.cast_natCast,abs_of_nonneg (by positivity)] at h1
    linarith
  · intro n
    obtain ⟨w,hw,hc'⟩ := Hc (e,n)
    have h2 := hc'.map J
    have hw' : J w=ι e^n := by
      apply Subtype.ext
      change diag (w : X → U) = _
      rw [hw];unfold F;rw [map_pow];rfl
    rw [hw'] at h2
    refine ⟨_,h2,?_⟩
    dsimp [budget,t];push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ n*r e)]

/-- Countably many prescribed seminorms, simultaneously, in a two-generator group.
The mixed value is the maximum over the blocks. -/
theorem binary_scl (I J : Type) [Nonempty I] [Countable I] [Countable J]
    (N : I → Seminorm ℝ (J →₀ ℝ)) :
    ∃ (G : Type) (_ : Group G), Binary G ∧ ∃ ι : Grid I J →* G, Injective ι ∧
      (∀ i v, scl (ι (Multiplicative.ofAdd (Finsupp.single i v))) = N i (scalar v)) ∧
      ∀ e : Grid I J, IsGreatest (Set.range fun i => N i (scalar (e.toAdd i))) (scl (ι e)) := by
  obtain ⟨φ,hφ,hu,hl⟩ := actions N
  let : Countable (Grid I J) := Multiplicative.toAdd.injective.countable
  obtain ⟨G,hG,hfg,ι,hi,e⟩ := binary_transport φ (maximum N) hφ hu hl
  refine ⟨G,hG,hfg,ι,hi,fun i v => (e _).trans (maximum_single N i v),?_⟩
  intro a
  rw [e]
  refine ⟨⟨(largest N a).choose,rfl⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (largest N a).choose_spec i

end DiagonalAmalgam.Rot
end
