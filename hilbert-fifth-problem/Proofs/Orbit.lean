module
public import Proofs.Window
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
local notation "μ" => (Measure.haar : Measure G)


theorem telescope (f : ℕ → ℝ) (B E : ℝ) (b : ∀ i, |f i| ≤ B)
    (n : ℕ) (h : ∀ i < n, |(f (i+1)-f i) - (f 1 - f 0)| ≤ E) :
    n*|f 1 - f 0| ≤ 2*B + n*E := by
  have p (m : ℕ) (hm : m ≤ n) : |f m - f 0 - m*(f 1-f 0)| ≤ m*E := by
    induction m with
    | zero => simp
    | succ i ih =>
      have u := abs_le.mp (ih (by omega))
      have v := abs_le.mp (h i hm)
      rw [Nat.cast_succ,abs_le]
      constructor <;> linarith
  have k := abs_le.mp (p n le_rfl)
  have a := abs_le.mp (b n)
  have c := abs_le.mp (b 0)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,abs_le]
  simp only [Nat.abs_cast]
  constructor <;> linarith

omit [T2Space G] in theorem vanish {U W : Set G} (_w : IsCompact W) (ws : W ⊆ U) (s : U⁻¹ = U)
    (f : G → ℝ) (supp : ∀ x ∉ U*U, f x = 0)
    {x : G} (hx : x ∉ U^3) : avg W f x = 0 := by
  unfold avg
  apply setIntegral_eq_zero_of_forall_eq_zero
  rintro _ ⟨z,hz,rfl⟩
  apply supp
  intro h
  apply hx
  have hi : z⁻¹ ∈ U := by rw [← s]; simpa using ws hz
  rw [pow_succ,sq]
  exact ⟨_,h,_,hi,mul_inv_cancel_right _ _⟩

theorem orbit {U W : Set G} (w : IsCompact W) (ws : W ⊆ U) (s : U⁻¹ = U)
    (c : IsCompact (closure U)) (u : U ∈ 𝓝 (1:G)) {ε : ℝ} (p : 0 < ε) :
    ∃ V ∈ 𝓝 (1:G), ∀ (f : G → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ x ∉ U*U, f x = 0) → ∀ (q x : G) (D : ℝ), (∀ y, |f (q*y)-f y| ≤ D) →
    ∀ n : ℕ, (∀ i < n, q^i ∈ V) →
    n*|avg W f (q*x) - avg W f x| ≤ 2*(μ).real W + n*(ε*D) := by
  let L := closure U
  let K := L^3 ∪ (L⁻¹ * L^3)
  have cl : IsCompact (L^3) := by rw [pow_succ,sq]; exact (c.mul c).mul c
  have kc : IsCompact K := cl.union (c.inv.mul cl)
  obtain ⟨V,hv,h⟩ := eventually_iff_exists_mem.mp (translation kc w p)
  refine ⟨V ∩ interior U,?_,?_⟩
  · exact inter_mem hv (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr u))
  intro f mf bf sf q x D hd n hn
  by_cases k : x ∈ K
  · let r (i : ℕ) := avg W f (q^i*x)
    have t := telescope r ((μ).real W) (ε*D) (fun _ => av_bound w f bf _) n
    simp only [r,pow_one,pow_zero,one_mul] at t
    apply t
    intro i hi
    rw [pow_succ',mul_assoc,diff w f bf mf,diff w f bf mf]
    exact h _ (hn _ hi).1 x k _ ((mf.comp (continuous_const.mul continuous_id).measurable).sub mf) _ hd
  have hd0 := (abs_nonneg _).trans (hd 1)
  have hw0 : 0 ≤ (μ).real W := ENNReal.toReal_nonneg
  by_cases t : n ≤ 1
  · have u := abs_le.mp (av_bound w f bf (q*x))
    have v := abs_le.mp (av_bound w f bf x)
    interval_cases n <;> simp only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul] <;>
      first | positivity | (rw [abs_le]; constructor <;> nlinarith)
  have ql : q ∈ L := subset_closure (interior_subset (by simpa using (hn 1 (by omega)).2))
  have sub : U^3 ⊆ L^3 := Set.pow_subset_pow_left subset_closure
  have nx : x ∉ U^3 := fun e => k (.inl (sub e))
  have nqx : q*x ∉ U^3 := fun e => k (.inr ⟨q⁻¹,by simpa using ql,_,sub e,inv_mul_cancel_left _ _⟩)
  rw [vanish w ws s f sf nqx,vanish w ws s f sf nx,sub_zero,abs_zero,mul_zero]
  positivity
end Gleason
