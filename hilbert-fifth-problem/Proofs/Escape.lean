module
public import Proofs.Infimum
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}


omit [LocallyCompactSpace G] [IsTopologicalGroup G] [T2Space G] in
theorem leaves (u : Window U) (s : Isolated U) {V : Set G} (v : V ⊆ U)
    {q : G} (h : q ≠ 1) : ∃ n : ℕ, q^n ∉ V := by
  obtain ⟨i,k⟩ := s q h
  exact ⟨i,fun e => k (in_triple u.one (v e))⟩

omit [LocallyCompactSpace G] in
theorem compare (u : Window U) (s : Isolated U) {V : Set G} (v : V ∈ 𝓝 (1:G)) (sub : V ⊆ U) :
    ∃ J : ℝ, 0 < J ∧ ∀ q : G, q ≠ 1 → 0 < (powerExit V q : ℝ) ∧ norm V q ≤ J*norm U q := by
  obtain ⟨k,kp,b⟩ := uniform u s v
  refine ⟨k,by positivity,fun q hq => ?_⟩
  have t := at_exit (leaves u s (Subset.rfl : U ⊆ U) hq)
  have p := at_exit (leaves u s sub hq)
  have a : 0 < (powerExit V q:ℝ) := by
    have e : powerExit V q ≠ 0 := fun z => p (by rw [z,pow_zero]; exact mem_of_mem_nhds v)
    positivity
  obtain ⟨j,l,g⟩ := b _ p
  have d : powerExit U q ≤ powerExit V q*k := by
    apply le_trans _ (Nat.mul_le_mul_left _ l)
    by_contra! m
    rw [← pow_mul] at g
    exact g (in_triple u.one (before m))
  have y : 0 < (powerExit U q:ℝ) := by
    have e : powerExit U q ≠ 0 := fun z => t (by rw [z,pow_zero]; exact u.one)
    positivity
  refine ⟨a,?_⟩
  unfold norm
  field_simp
  exact_mod_cast d

theorem wordBarrier (u : Window U) (s : Isolated U) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : List G, l.prod ∉ U → c ≤ cost (norm U) l := by
  obtain ⟨J,hj,b⟩ := uniform u s (u.openSet.mem_nhds u.one)
  let ε : ℝ := 1/(4*J)
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨V,hv,h⟩ := smooth u p
  obtain ⟨K,hk,t⟩ := compare u s (inter_mem hv (u.openSet.mem_nhds u.one)) inter_subset_right
  refine ⟨ε/(2*K),by positivity,fun l out => ?_⟩
  obtain ⟨Q,a,z,al,r,hr,m,rk⟩ := cut_word (w := norm U) u.one
    (fun q => by unfold norm; positivity)
    (fun _ ne => norm_pos u.one (leaves u s Subset.rfl ne)) (norm_sym u.sym) l out
  have ha := z.pos
  obtain ⟨f,one,zero,d⟩ := h Q _ a z
  let C := 2*K + ε/a
  have cp : 0 < C := by unfold C; positivity
  have pc (q : G) (hq : q ∈ Q) (x : G) : |f (q*x)-f x| ≤ C*norm U q := by
    by_cases ne : q = 1
    · simp [ne,norm_one u.one]
    obtain ⟨e,g⟩ := t q ne
    have v := d q hq x (powerExit (V ∩ U) q) (fun _ hi => (before hi).1)
    have j : |f (q*x)-f x| ≤ 2*norm (V ∩ U) q + ε*(norm U q/a) := by
      apply le_of_mul_le_mul_left _ e
      rw [mul_add,show (powerExit (V ∩ U) q:ℝ)*(2*norm (V ∩ U) q) = 2 by unfold norm; field_simp]
      exact v
    refine j.trans ?_
    unfold C
    rw [add_mul,mul_assoc,show ε/a * norm U q = ε * (norm U q/a) by ring]
    exact add_le_add_left (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)) _
  obtain ⟨j,jl,je⟩ := b r.prod m
  obtain ⟨v,pv,ev,cv⟩ := repeated r hr (norm U) j
  have bnd := travel _ _ _ C pc v pv
  rw [cv,ev,zero _ (fun he => je (Set.pow_subset_pow_left subset_closure he)),one] at bnd
  norm_num at bnd
  have step : 1 ≤ C * (J*(2*a)) :=
    bnd.trans (mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast jl)
      rk.le (cost_nonneg z.nonneg hr) (by positivity)) cp.le)
  have eq : C * (J*(2*a)) = (2*K*a + ε)*(2*J) := by unfold C; field_simp
  have eps : ε*(4*J) = 1 := by unfold ε; field_simp
  rw [eq] at step
  apply le_trans _ al
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < J by positivity)
  linarith

theorem escape (u : Window U) (s : Isolated U) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : List G, c*norm U l.prod ≤ cost (norm U) l := by
  obtain ⟨c,p,h⟩ := wordBarrier u s
  refine ⟨c,p,fun l => ?_⟩
  by_cases e : l.prod = 1
  · rw [e,norm_one u.one,mul_zero]
    exact cost_nonneg (Q := univ) (fun _ _ => by unfold norm; positivity) (fun _ _ => mem_univ _)
  have ex := at_exit (leaves u s Subset.rfl e)
  have hp : 0 < (powerExit U l.prod:ℝ) := by
    have ne : powerExit U l.prod ≠ 0 := fun k => ex (by rw [k,pow_zero]; exact u.one)
    positivity
  obtain ⟨r,_,y,z⟩ := repeated l (Q := univ) (fun _ _ => mem_univ _) (norm U) (powerExit U l.prod)
  have r' := h r (y ▸ ex)
  rw [z] at r'
  unfold norm
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,mul_comm]
  exact r'
end Gleason
