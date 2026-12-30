module

public import Proofs.Sections

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D] {f g : C G}

def Reps (U V : Subgroup G) (R : Finset G) :=
  (∀ a ∈ R, a ∈ V) ∧ (∀ x ∈ V, ∃ a ∈ R, x*a⁻¹ ∈ U) ∧
  (∀ x ∈ R, ∀ y ∈ R, x*y⁻¹ ∈ U → x = y)

def transfer (R : Finset G) (f : C G) : C G :=
  fun l => ∑ x ∈ R, pull (x*·) f l

theorem reps (U V : Subgroup G) [U.FiniteIndex] : ∃ R, Reps U V R := by
  let t (x : G) : G ⧸ U := QuotientGroup.mk x⁻¹
  let S := t '' (V : Set G)
  have he (x y : G) : t x = t y ↔ x*y⁻¹ ∈ U := by simp [t,QuotientGroup.eq]
  have h (z : S) : ∃ x ∈ V, t x = z.val := z.property
  choose x hx ha using h
  let R := Set.range x
  have hr : R.Finite := Set.finite_range _
  refine ⟨hr.toFinset,?_,?_,?_⟩
  · intro a h
    obtain ⟨z,rfl⟩ := hr.mem_toFinset.mp h
    exact hx z
  · intro a h
    let z : S := ⟨t a,a,h,rfl⟩
    exact ⟨x z,hr.mem_toFinset.mpr ⟨z,rfl⟩,(he _ _).mp (ha z).symm⟩
  intro a h b h' he'
  obtain ⟨z,rfl⟩ := hr.mem_toFinset.mp h
  obtain ⟨w,rfl⟩ := hr.mem_toFinset.mp h'
  exact congrArg x (Subtype.ext ((ha z).symm.trans (((he _ _).mpr he').trans (ha w))))

lemma transfer_invariant {U V : Subgroup G} {R : Finset G}
    (hr : Reps U V R) {f : C G} (hf : Invariant U f) :
    Invariant V (transfer R f) := by
  intro x hx
  funext l
  let i (a : G) (ha : a ∈ R) := (hr.2.1 (a*x) (V.mul_mem (hr.1 _ ha) hx)).choose
  have hi (a : G) (ha : a ∈ R) : i a ha ∈ R ∧ a*x*(i a ha)⁻¹ ∈ U :=
    (hr.2.1 (a*x) (V.mul_mem (hr.1 _ ha) hx)).choose_spec
  change transfer R f _ = transfer R f _
  unfold transfer
  apply Finset.sum_bij i (fun a ha => (hi a ha).1)
  · intro a ha b hb he
    have hh := U.mul_mem (hi a ha).2 (U.inv_mem (hi b hb).2)
    rw [he] at hh
    apply hr.2.2 _ ha _ hb
    simpa [mul_assoc] using hh
  · intro b hb
    obtain ⟨a,ha,he⟩ := hr.2.1 (b*x⁻¹) (V.mul_mem (hr.1 _ hb) (V.inv_mem hx))
    refine ⟨a,ha,(hr.2.2 _ hb _ (hi a ha).1 ?_).symm⟩
    simpa [mul_assoc] using U.mul_mem he (hi a ha).2
  intro a ha
  have e := congrArg (pull (i a ha*·)) (hf _ (hi a ha).2)
  rw [pull_comp] at e
  have he := congrFun e l
  simpa [pull,List.map_map,Function.comp_def,mul_assoc] using he

end ProfiniteFibres.Bounded
