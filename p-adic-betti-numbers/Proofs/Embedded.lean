module

public import Proofs.Mixed

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Affine Classical Filter
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime]

def InjectiveAcross (Γ D : Type) [Group Γ] [Group D] [TopologicalSpace D] (y : ℕ → ℤ_[p]) : Prop :=
  ∃ π : Γ →* D, Function.Injective π ∧ DenseRange π ∧ ∀ q : ℕ, GoodChar p q →
    ∀ (K : Type) [Field K] [CharP K q], ∀ U : ℕ → Subgroup D, Chain U →
      Tendsto (fun i => (bettiOne K ((U i).comap π) : ℤ_[p])) atTop (𝓝 (y q))

def Separates (G : Type) [Group G] : Prop :=
  ∀ s : Finset G, ∃ f : G →* FreeGroup Bool, ∀ x ∈ s, x ≠ 1 → f x ≠ 1

def ProTarget (p : ℕ) (D : Type) [Group D] [TopologicalSpace D] : Prop :=
  CompactSpace D ∧ IsTopologicalGroup D ∧
  (∀ (g : D) (n : ℕ), 0 < n → g^n = 1 → g = 1) ∧
  ∃ U : ℕ → Subgroup D, Chain U ∧ ∀ i, ∃ n : ℕ, (U i).index = p^n

lemma big_target (p : ℕ) [hp : Fact p.Prime] : ProTarget p (Big p) := by
  refine ⟨inferInstance,inferInstance,?_,filtration p,fil_chain p,?_⟩
  · intro g n hn he
    apply Prod.ext
    · exact (pow_left_injective (Nat.ne_of_gt hn)) ((congrArg Prod.fst he).trans (one_pow n).symm)
    · exact Congruence.torsionfree _ n hn (congrArg Prod.snd he)
  intro i
  obtain ⟨n,h⟩ := power_card (p:=p) i
  refine ⟨n,?_⟩
  change (Subgroup.comap (reduction p i) ⊥).index = _
  rw [Subgroup.index_comap_of_surjective _ (reduction_surj _),Subgroup.index_bot,h]

lemma discriminated (p : ℕ) [Fact p.Prime] : Separates (Source (clean p)) := by
  intro s
  let e := word (clean p)
  let B := Row (clean p) ⊕ Core (Row (clean p)) (Vars p ⊕ Tokens p)
  let := Fintype.ofFinite B
  let n := Fintype.card B + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨g⟩ : Nonempty (B ↪ ZMod n) :=
    Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact Nat.le_succ _)
  have he (x : Source (clean p)) (_ : x ∈ s) :
      ∀ᶠ k in atTop, x ≠ 1 → twist e k x ≠ 1 := by
    by_cases h : x=1
    · simp [h]
    · simpa [h] using separates e h
  obtain ⟨k,hk⟩ := (eventually_all_finset s |>.mpr he).exists
  exact ⟨(Grid.wiring g).comp (twist e k),fun x hx h hh =>
    hk x hx h (Grid.wiring_inj g (hh.trans (map_one _).symm))⟩

variable (θ : Source (clean p) →* Congruence.P p) (hθ : Good θ)
    (r : ℕ) (b w u v : ℤ_[p])
include hθ

lemma embedded_limit (K : Type) [Field K] [NeZero (p : K)] (y : ℤ_[p])
    (hl : Tendsto (fun i => 1 + (total K r b w u v (i+4) : ℤ_[p])) atTop (𝓝 y))
    (U : ℕ → Subgroup (Big p)) (hc : Chain U) :
    Tendsto (fun i => (bettiOne K ((U i).comap (faith θ r b w u v)) : ℤ_[p]))
      atTop (𝓝 y) := by
  let f (i : ℕ) := 1 + (total K r b w u v i : ℤ_[p])
  have H : Tendsto f atTop (𝓝 y) := (tendsto_add_atTop_iff_nat 4).mp hl
  rw [Metric.tendsto_nhds] at H ⊢
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.mp (H (ε/2) (half_pos he))
  obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p (half_pos he)
  let t := max m k
  obtain ⟨i,hi⟩ := cofinal U hc.1 hc.2.2.1 hc.2.2.2 (filtration p t) ((fil_chain p).1 _)
  refine eventually_atTop.mpr ⟨i,fun j hj => ?_⟩
  have := hc.2.1 j
  have hc' := fil_chain p
  obtain ⟨N,hN⟩ := cofinal (filtration p) hc'.1 hc'.2.2.1 hc'.2.2.2 (U j) (hc.1 j)
  let q := QuotientGroup.mk' (U j)
  have hq : q.ker = U j := QuotientGroup.ker_mk' _
  obtain ⟨s,hs,eq⟩ := mixed q (QuotientGroup.mk'_surjective _) (N:=N) (m:=t)
    (by rwa [hq]) (by rw [hq]; exact (hc.2.2.1 hj).trans hi) θ hθ r b w u v K
  rw [show (q.comp (faith θ r b w u v)).ker = q.ker.comap (faith θ r b w u v) from rfl,hq] at eq
  have heq : PadicInt.toZModPow t (bettiOne K ((U j).comap (faith θ r b w u v)) : ℤ_[p]) =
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

lemma embedded_across (y : ℕ → ℤ_[p])
    (h : ∀ q : ℕ, GoodChar p q → ∀ (K : Type) [Field K] [CharP K q],
      Tendsto (fun i => 1 + (total K r b w u v (i+4) : ℤ_[p])) atTop (𝓝 (y q))) :
    InjectiveAcross (Source (clean p)) (Big p) y := by
  refine ⟨faith θ r b w u v,faith_mono θ hθ _ _ _ _ _,dense_faith θ hθ _ _ _ _ _,?_⟩
  intro q hq K _ _
  have : NeZero (p : K) := ⟨Weyl.characteristic_ne K hp.out hq⟩
  exact embedded_limit θ hθ r b w u v K _ (h q hq K)

omit hθ in
theorem five (p : ℕ) [Fact p.Prime] :
    ∃ (A I D : Type) (_ : Fintype A) (_ : Fintype I) (_ : Group D) (_ : TopologicalSpace D)
      (w : I → FreeGroup A) (L : Subgroup (Two ℤ_[p])),
      IsOpen (L : Set (Two ℤ_[p])) ∧ AffineModel p D ∧ ProTarget p (D × L) ∧
      let Γ := PresentedGroup (Set.range w)
      Separates Γ ∧ (∀ α : ℤ_[p], InjectiveAcross Γ (D × L) (fun _ => α)) ∧
      (∀ (S : Set ℕ) (z : ℤ), ∃ y : ℕ → ℤ_[p], Outcome p S z y ∧
        InjectiveAcross Γ (D × L) y) := by
  obtain ⟨θ,hθ⟩ := has_good p
  let := Fintype.ofFinite (clean p)
  refine ⟨Alphabet (clean p),Row (clean p),Target p,inferInstance,inferInstance,
    inferInstance,inferInstance,rel (word (clean p)),Congruence.closed p,
    Congruence.open_group p,model,big_target p,discriminated p,?_,?_⟩
  · intro α
    obtain ⟨r,b,_,_,h⟩ := common_tower α
    exact embedded_across θ hθ r b 1 1 1 _ h
  · intro S z
    obtain ⟨r,b,w,u,v,y,_,_,_,_,_,h,hO⟩ := prescribe_tower (p:=p) S z
    exact ⟨y,hO,embedded_across θ hθ r b w u v y h⟩

end PadicBetti.Power
