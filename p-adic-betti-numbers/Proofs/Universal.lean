module

public import Proofs.AnyCover
public import Proofs.Weyl

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine Filter
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime]

def Chain {D : Type} [Group D] [TopologicalSpace D] (U : ℕ → Subgroup D) : Prop :=
  (∀ i, IsOpen (U i : Set D)) ∧ (∀ i, (U i).Normal) ∧ Antitone U ∧ (⨅ i, U i) = ⊥

/-- All the specified values occur on the same homomorphism, independently
of coefficient field and choice of open normal chain. -/
def Across (Γ D : Type) [Group Γ] [Group D] [TopologicalSpace D] (y : ℕ → ℤ_[p]) : Prop :=
  ∃ π : Γ →* D, DenseRange π ∧ ∀ q : ℕ, GoodChar p q →
    ∀ (K : Type) [Field K] [CharP K q], ∀ U : ℕ → Subgroup D, Chain U →
      Tendsto (fun i => (bettiOne K ((U i).comap π) : ℤ_[p])) atTop (𝓝 (y q))

/-- The noncommutative two-dimensional affine target in integral coordinates.
Its open normal chain also records the pro-p property. -/
def AffineModel (p : ℕ) [Fact p.Prime] (D : Type) [Group D] [TopologicalSpace D] : Prop :=
  CompactSpace D ∧ IsTopologicalGroup D ∧ IsMulTorsionFree D ∧
  (∀ U : Subgroup D, U.index ≠ 0 → ∃ a ∈ U, ∃ b ∈ U, a*b ≠ b*a) ∧
  (∃ c : D ≃ₜ ℤ_[p] × ℤ_[p], ∀ g h : D,
    c (g*h) = ((c g).1 + (1 + (p:ℤ_[p])^2 * (c g).1) * (c h).1,
               (c g).2 + (1 + (p:ℤ_[p])^2 * (c g).1) * (c h).2)) ∧
  ∃ U : ℕ → Subgroup D, Chain U ∧ ∀ i, (U i).index = p^(2*i)

theorem model : AffineModel p (Target p) :=
  ⟨inferInstance,inferInstance,inferInstance,Target.no_abelian,
    ⟨Target.chart,fun _ _ => rfl⟩,
    Target.levels p,⟨Target.level_open,fun _ => by unfold Target.levels; infer_instance,Target.level_anti,Target.level_inf⟩,
    Target.level_index⟩

theorem chain_limit (n r : ℕ) (b w u v : ℤ_[p]) (K : Type) [Field K] [NeZero (p : K)]
    (y : ℤ_[p]) (hl : Tendsto (fun i => 1 + (total K r b w u v (i+4) : ℤ_[p])) atTop (𝓝 y))
    (U : ℕ → Subgroup (Target p)) (hc : Chain U) :
    Tendsto (fun i => (bettiOne K ((U i).comap (assign n r b w u v)) : ℤ_[p]))
      atTop (𝓝 y) := by
  let f (i : ℕ) := 1 + (total K r b w u v i : ℤ_[p])
  have H : Tendsto f atTop (𝓝 y) := (tendsto_add_atTop_iff_nat 4).mp hl
  rw [Metric.tendsto_nhds] at H ⊢
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.mp (H (ε/2) (half_pos he))
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p (half_pos he)
  let t := max m k
  obtain ⟨i,hi⟩ := cofinal U hc.1 hc.2.2.1 hc.2.2.2 (Target.levels p t)
    (Target.level_open _)
  refine eventually_atTop.mpr ⟨i,fun j hj => ?_⟩
  have := hc.2.1 j
  obtain ⟨s,hs,eq⟩ := any_cover (K:=K) n r b w u v (U j) (hc.1 j)
    ((hc.2.2.1 hj).trans hi)
  have heq : PadicInt.toZModPow t (bettiOne K ((U j).comap (assign n r b w u v)) : ℤ_[p]) =
      PadicInt.toZModPow t (f s) := by
    simpa only [f,map_natCast,map_add,map_one] using eq
  have e : (p:ℝ)^(-(t:ℤ)) ≤ (p:ℝ)^(-(m:ℤ)) := by
    apply zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_le)
    exact neg_le_neg (by exact_mod_cast le_max_left m k)
  apply lt_of_le_of_lt (dist_triangle _ (f s) y)
  rw [← add_halves ε]
  refine add_lt_add (lt_of_le_of_lt ?_ (e.trans_lt hm)) (hk s (by dsimp [t] at hs; omega))
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,heq,sub_self]

theorem across (n r : ℕ) (b w u v : ℤ_[p]) (y : ℕ → ℤ_[p])
    (h : ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
      Tendsto (fun i => 1 + (total K r b w u v (i+4) : ℤ_[p])) atTop (𝓝 (y q))) :
    Across (GroupOf p n) (Target p) y := by
  refine ⟨assign n r b w u v,dense n r b w u v,?_⟩
  intro q hq K _ _
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  exact chain_limit n r b w u v K _ (h q hq K)

/-- Theorem 1 for the compact two-dimensional affine group, including
the C′(1/6) presentation and independence of the open normal chain. -/
theorem affine_case (p : ℕ) [Fact p.Prime] :
    ∃ (A I D : Type) (_ : Fintype A) (_ : Fintype I) (_ : Group D) (_ : TopologicalSpace D)
      (w : I → List (A × Bool)), Sixth w ∧ AffineModel p D ∧
      let Γ := PresentedGroup (Set.range fun i => FreeGroup.mk (w i))
      (∀ α : ℤ_[p], Across Γ D (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧ Across Γ D y) := by
  let : Fintype (system p) := (system_finite p).fintype
  obtain ⟨n,hs⟩ := Construction.small (system p)
  refine ⟨Construction.Generators (system p) n,system p,Target p,inferInstance,inferInstance,
    inferInstance,inferInstance,_,hs,model,?_,?_⟩
  · intro α
    obtain ⟨r,b,_,_,h⟩ := common_tower α
    exact across n r b 1 1 1 _ h
  · intro S z
    obtain ⟨r,b,w,u,v,y,_,_,_,_,_,h,hO⟩ := prescribe_tower (p:=p) S z
    exact ⟨y,hO,across n r b w u v y h⟩

end PadicBetti.Covers
