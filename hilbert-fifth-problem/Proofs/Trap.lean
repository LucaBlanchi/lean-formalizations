module
public import Proofs.Smooth
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}


section
omit [LocallyCompactSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem power_word (n : ℕ) (Q : Set G) (x : G) :
    x ∈ Q^n ↔ ∃ l : List G, letters Q l ∧ l.length=n ∧ l.prod=x := by
  induction n generalizing x with
  | zero => simp [letters,eq_comm]
  | succ n ih =>
    rw [pow_succ']
    constructor
    · rintro ⟨g,hg,y,hy,rfl⟩
      obtain ⟨l,p,rfl,rfl⟩ := (ih y).mp hy
      exact ⟨g::l,by simp [letters,hg]; exact p,rfl,rfl⟩
    rintro ⟨_|⟨g,l⟩,p,r,e⟩
    · simp at r
    exact ⟨g,p _ (by simp),l.prod,(ih _).mpr ⟨l,fun y hy => p y (by simp [hy]),
      by simpa using r,rfl⟩,e⟩

omit [Group G] in theorem ones (l : List G) : cost (fun _ => 1) l = l.length := by
  induction l with
  | nil => simp [cost]
  | cons g l ih => simp [cost,add_comm] at *

theorem unit_cut {n : ℕ} (hn : 0 < n) (i : 1 ∈ Q) (j : ∀ q ∈ Q, q⁻¹ ∈ Q)
    (b : Q^n ⊆ U) : Cut U Q (fun _ => 1) n := by
  refine ⟨by positivity,by simp,fun q hq => ⟨j q hq,rfl⟩,?_⟩
  intro l hl k
  rw [ones,Nat.cast_lt] at k
  exact b (Set.pow_subset_pow_right i k.le ((power_word _ _ _).mpr ⟨l,hl,rfl,rfl⟩))

end

theorem finite_trap (u : Window U) (m : ℕ) (hm : 0 < m) :
    ∃ V ∈ 𝓝 (1:G), V⁻¹ = V ∧ ∀ Q : Set G, 1 ∈ Q → (∀ q ∈ Q, q⁻¹ ∈ Q) →
      (∀ q ∈ Q, ∀ i : ℕ, q^i ∈ V) → ∀ n : ℕ, 0 < n → Q^n ⊆ U → Q^(m*n) ⊆ U^3 := by
  let ε : ℝ := 1/(2*m)
  obtain ⟨V,hv,h⟩ := smooth u (ε := ε) (by unfold ε; positivity)
  have vi : V⁻¹ ∈ 𝓝 (1:G) := by simpa using (continuous_inv.continuousAt.preimage_mem_nhds (x:=(1:G)) (by simpa using hv : V ∈ 𝓝 ((1:G)⁻¹)))
  refine ⟨V ∩ V⁻¹,inter_mem hv vi,by simp [inter_comm],?_⟩
  intro Q i j r n hn b g hg
  obtain ⟨f,one,zero,c⟩ := h Q _ _ (unit_cut hn i j b)
  have lip (q : G) (hq : q ∈ Q) (x : G) : |f (q*x)-f x| ≤ ε*(1/n) := by
    by_contra! h'
    have hp := sub_pos.mpr h'
    obtain ⟨k,hk⟩ := exists_nat_gt (2 / (|f (q*x)-f x| - ε*(1/n)))
    have hh := (div_lt_iff₀ hp).mp hk
    linarith [c q hq x k (fun a _ => (r q hq a).1)]
  obtain ⟨l,hl,le,rfl⟩ := (power_word _ _ _).mp hg
  have v := travel Q (fun _ => 1) f (ε*(1/n)) (fun q hq x => by simpa using lip q hq x) l hl
  by_contra e
  rw [zero _ e,one,ones,le,Nat.cast_mul] at v
  have eq : ε*(1/(n:ℝ))*(m*n) = 1/2 := by unfold ε; field_simp
  rw [eq] at v
  norm_num at v

end Gleason
