module
public import Proofs.Power.Finite
public import Proofs.SmallOpen

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

variable [TopologicalSpace G]

/-- Open normal subgroups of p-power index separate points. -/
def Pro (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :=
  ∀ x : G, x ≠ 1 → ∃ N : Subgroup G, Open N ∧ Basic p N ∧ x ∉ N

def Potent (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  ∀ x y : G, delta x y ∈
    (Subgroup.closure (Set.range fun z : G => z^(if p = 2 then p*p else p))).topologicalClosure

abbrev TestOpen (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :=
  {N : Subgroup G // Open N ∧ Basic p N}

instance normalTest (N : TestOpen p G) : N.val.Normal := N.property.2.1
instance inhabitedTest (p : ℕ) : Nonempty (TestOpen p G) :=
  ⟨⟨⊤,by unfold Open; simp,Basic.top p⟩⟩

abbrev π (N : TestOpen p G) := QuotientGroup.mk' N.val

def P (p i : ℕ) : Subgroup G := ⨅ N : TestOpen p G, (D p i).comap (π N)

lemma test : x ∈ P p i ↔ ∀ N : TestOpen p G, π N x ∈ D p i :=
  Subgroup.mem_iInf

instance normalP (p i : ℕ) : (P p i : Subgroup G).Normal where
  conj_mem := by
    intro x h g
    apply test.mpr
    intro N
    rw [map_mul,map_mul,map_inv]
    exact (normD _ _).conj_mem _ (test.mp h N) _

variable [IsTopologicalGroup G]

lemma testOpen (N : TestOpen p G) (K : Subgroup (G ⧸ N.val)) : Open (K.comap (π N)) := by
  apply Subgroup.isOpen_mono _ N.property.1
  intro x h
  change π N x ∈ K
  rw [show π N x = 1 from (QuotientGroup.eq_one_iff _).mpr h]
  exact K.one_mem

lemma closedP (p i : ℕ) : IsClosed ((P p i : Subgroup G) : Set G) := by
  rw [P, Subgroup.coe_iInf]
  exact isClosed_iInter fun N => (testOpen N _).closed

lemma transfer (h : Potent p G) (N : TestOpen p G) : Powerful p (G ⧸ N.val) := by
  intro a b
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N.val a
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N.val b
  rw [← map_delta]
  let q := if p = 2 then p*p else p
  let K := Subgroup.closure (Set.range fun z : G ⧸ N.val => z^q)
  have incl : Subgroup.closure (Set.range fun z : G => z^q) ≤ K.comap (π N) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨z,rfl⟩
    change π N (z^q) ∈ K
    rw [map_pow]
    exact Subgroup.subset_closure ⟨_,rfl⟩
  exact closure_minimal incl (testOpen N K).closed (h x y)

variable [Fact p.Prime]

instance fin (N : TestOpen p G) : Finite (G ⧸ N.val) := by
  have := N.property.2.finiteIndex
  infer_instance

omit [IsTopologicalGroup G] in
lemma isP (N : TestOpen p G) : IsPGroup p (G ⧸ N.val) := by
  rw [IsPGroup.iff_card]
  simpa only [Subgroup.index] using N.property.2.2

omit [IsTopologicalGroup G] in
lemma separates (hp : Pro p G) (hx : ∀ i, x ∈ P p i) : x = 1 := by
  by_contra h
  obtain ⟨L,lo,hl,ne⟩ := hp x h
  have : L.Normal := hl.1
  let N : TestOpen p G := ⟨L,lo,hl⟩
  have : Finite (G ⧸ L) := fin N
  obtain ⟨k,hk⟩ := terminate (isP N) (MonoidHom.id _)
  exact ne ((QuotientGroup.eq_one_iff (N:=N.val) x).mp (hk (test.mp (hx k) N)))

variable [CompactSpace G]

lemma powers (hp : Pro p G) (h : Potent p G) :
    x ∈ P p i ↔ ∃ z, z^(p^i) = x := by
  constructor
  · intro hx
    let T (N : TestOpen p G) : Set G := {z | (z^(p^i))⁻¹*x ∈ N.val}
    have closed (N : TestOpen p G) : IsClosed (T N) :=
      N.property.1.closed.preimage (show Continuous (fun z : G => (z^(p^i))⁻¹*x) by fun_prop)
    have dir : Directed (· ⊇ ·) T := by
      intro N M
      exact ⟨⟨N.val ⊓ M.val, IsOpen.inter N.property.1 M.property.1,
        N.property.2.inf M.property.2⟩,fun _ e => e.1,fun _ e => e.2⟩
    by_contra hn
    have dis : Disjoint Set.univ (⋂ N, T N) := by
      rw [Set.disjoint_left]
      intro z _ hz
      apply hn
      refine ⟨z,inv_mul_eq_one.mp ?_⟩
      by_contra nh
      obtain ⟨L,lo,hl,ne⟩ := hp _ nh
      exact ne (Set.mem_iInter.mp hz ⟨L,lo,hl⟩)
    obtain ⟨N,hn⟩ := isCompact_univ.elim_directed_family_closed T closed dis dir
    obtain ⟨a,ha⟩ := exact_powers (transfer h N) (isP N) (test.mp hx N)
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective N.val a
    refine Set.disjoint_left.mp hn (Set.mem_univ z) ?_
    change (z^(p^i))⁻¹*x ∈ N.val
    apply (QuotientGroup.eq_one_iff _).mp
    change π N _ = 1
    rw [map_mul,map_inv,map_pow,ha,inv_mul_cancel]
  · rintro ⟨z,rfl⟩
    exact test.mpr fun N => by rw [map_pow]; exact high _ _ _

end NonNormalTower.Power
