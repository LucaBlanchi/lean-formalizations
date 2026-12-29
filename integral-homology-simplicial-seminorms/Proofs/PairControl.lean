module

public import Proofs.CentralLift

@[expose] public section

namespace ZeroSeminorm.FiniteControl

open Filter
open scoped Classical
noncomputable section

variable {ι : Type} {L : Filter ι} {K : ι → Type} [∀ i, Group (K i)]
  {A B G T : Type} [Group A] [Group B] [Group G] [Group T]

theorem uniform [fg : Group.FG G] {P : ι → Subgroup G}
    (h : ∀ x, ∀ᶠ i in L, x ∈ P i) : ∀ᶠ i in L, ∀ x, x ∈ P i := by
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp fg
  filter_upwards [(eventually_all_finite hf).mpr (fun x _ => h x)] with i hi
  have ht := (Subgroup.closure_le (P i)).mpr (show S ⊆ P i from fun x hx => hi x hx)
  rw [hS] at ht
  exact fun x => ht (Subgroup.mem_top x)

theorem agree [Group.FG G] {f g : ∀ i, G →* K i}
    (h : ∀ x, ∀ᶠ i in L, f i x = g i x) : ∀ᶠ i in L, ∀ x, f i x = g i x :=
  uniform (P:=fun i => (f i).eqLocus (g i)) h

theorem commute [Group.FG A] [Group.FG B] {X : ∀ i, A →* K i} {Y : ∀ i, B →* K i}
    (h : ∀ x y, ∀ᶠ i in L, Commute (X i x) (Y i y)) :
    ∀ᶠ i in L, ∀ x y, Commute (X i x) (Y i y) := by
  have h₁ (x : A) : ∀ᶠ i in L, ∀ y, Commute (X i x) (Y i y) := by
    have H := uniform (P:=fun i => (Subgroup.centralizer {X i x}).comap (Y i))
      (L:=L) (fun y => (h x y).mono (fun i hi =>
        Subgroup.mem_centralizer_singleton_iff.mpr hi.symm.eq))
    exact H.mono fun i hi y => (Subgroup.mem_centralizer_singleton_iff.mp (hi y)).symm
  have H := uniform (P:=fun i => (Subgroup.centralizer (Set.range (Y i))).comap (X i))
    (L:=L) (fun x => (h₁ x).mono (fun i hi => Subgroup.mem_centralizer_iff.mpr (by
      rintro _ ⟨y,rfl⟩
      exact (hi y).symm.eq)))
  exact H.mono fun i hi x y => (Subgroup.mem_centralizer_iff.mp (hi x) _ ⟨y,rfl⟩).symm

def together (X Y : A →* T) (h : ∀ a b, Commute (X a) (Y b)) : A →* T where
  toFun a := X a * Y a
  map_one' := by simp
  map_mul' a b := by rw [map_mul,map_mul,(h b a).mul_mul_mul_comm]

theorem combine [fg : Group.FG A] {X Y Z : ∀ i, A →* K i}
    (hc : ∀ᶠ i in L, ∀ a b, Commute (X i a) (Y i b))
    (h : ∀ x, ∀ᶠ i in L, X i x * Y i x = Z i x) :
    ∀ᶠ i in L, ∀ x, X i x * Y i x = Z i x := by
  obtain ⟨S,hS,hf⟩ := Group.fg_iff.mp fg
  filter_upwards [hc,(eventually_all_finite hf).mpr (fun x _ => h x)] with i hi ht
  have he : together (X i) (Y i) hi = Z i :=
    MonoidHom.eq_of_eqOn_dense hS fun x hx => ht x hx
  exact fun x => DFunLike.congr_fun he x

variable {f : ∀ i, G → K i}

theorem Local.commute (hf : Local L f) {x y : G} (h : Commute x y) :
    ∀ᶠ i in L, Commute (f i x) (f i y) := by
  filter_upwards [hf x y,hf y x] with i hi hj
  rw [h.eq,hj] at hi
  exact hi.symm

/-- If the diagonal is correctible then so are the individual coordinates. -/
theorem coordinate [Group.FG A] (hA : commutator A = ⊤) (hs : Splits A)
    (x y : A →* G) (hc : ∀ a b, Commute (x a) (y b)) (hf : Local L f)
    (d : ∀ i, A →* K i) (hd : ∀ a, ∀ᶠ i in L, d i a = f i (x a * y a)) :
    ∃ g, Tracks L (fun i => f i ∘ x) g := by
  obtain ⟨α,hα,π,hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp ‹Group.FG A›
  let X := eval π (fun i => f i ∘ x)
  let Y := eval π (fun i => f i ∘ y)
  have hx : Tracks L (fun i => f i ∘ x ∘ π) X := (hf.comp x).words π
  have hy : Tracks L (fun i => f i ∘ y ∘ π) Y := (hf.comp y).words π
  have he : ∀ᶠ i in L, ∀ a b, Commute (X i a) (Y i b) := by
    apply commute
    intro a b
    filter_upwards [hx a,hy b,hf.commute (hc (π a) (π b))] with i h₁ h₂ h₃
    rw [h₁,h₂]
    exact h₃
  have hu : ∀ᶠ i in L, ∀ a, X i a * Y i a = d i (π a) := by
    apply combine (Z:=fun i => (d i).comp π) he
    intro a
    filter_upwards [hx a,hy a,hd (π a),hf (x (π a)) (y (π a))] with i h₁ h₂ h₃ h₄
    rw [h₁,h₂,MonoidHom.comp_apply,h₃,h₄]
    rfl
  exact correct_center hs hA (hf.comp x) π hπ X hx
    ((he.and hu).mono fun i hi => central_rel π (X i) (Y i) (d i) hi.1 hi.2)

end
end ZeroSeminorm.FiniteControl
