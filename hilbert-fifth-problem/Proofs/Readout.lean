module
public import Proofs.Observable
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U : Set G}

omit [LocallyCompactSpace G] in
theorem Sensor.detect (d : Sensor U) (u : Window U) (s : Isolated U) :
    ∃ (I : Finset G) (c : ℝ), 0 < c ∧
    ∀ q : G, q ≠ 1 → ∃ x ∈ I, c * norm U q ≤ |d.f (q*x) - d.f x| := by
  let K := (closure U)^3
  have k : IsCompact K := by
    unfold K; rw [pow_succ,sq]; exact (u.compact.mul u.compact).mul u.compact
  obtain ⟨j,hj,b⟩ := uniform u s (u.openSet.mem_nhds u.one)
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  let c := d.f 1/(2*j)
  have cp : 0 < c := div_pos d.one (by positivity)
  obtain ⟨V,hV,o,i⟩ := mem_nhds_iff.mp (d.flat K k c cp)
  let W (x : G) := (fun z => z*x⁻¹) ⁻¹' V
  have cover : K ⊆ ⋃ x ∈ K, W x :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,by simpa [W]⟩
  obtain ⟨I,hI,fin,t⟩ := k.elim_finite_subcover_image
    (show ∀ x ∈ K, IsOpen (W x) from fun x _ => o.preimage (by fun_prop)) cover
  refine ⟨fin.toFinset,c,cp,fun q hq => ?_⟩
  let n := powerExit U q
  have ex := at_exit (leaves u s Subset.rfl hq)
  have np : 0 < (n:ℝ) := by
    have e : n ≠ 0 := fun hn => ex (by change q^n ∈ U;rw [hn,pow_zero];exact u.one)
    positivity
  obtain ⟨l,hl,e⟩ := b _ ex
  have z : ∃ m : ℕ, q^m ∉ K := ⟨n*l,by rw [pow_mul];exact e⟩
  let m := powerExit K q
  have ml : (m:ℝ) ≤ n*j := by
    have mn : m ≤ n*l := Nat.sInf_le (by rw [mem_ofPred,pow_mul];exact e)
    exact_mod_cast mn.trans (Nat.mul_le_mul_left n hl)
  have pn : 0 < norm U q := norm_pos u.one (leaves u s Subset.rfl hq)
  suffices ∃ y ∈ K, 2*c * norm U q ≤ |d.f (q*y)-d.f y| by
    obtain ⟨y,hy,r⟩ := this
    obtain ⟨x,hx,xy⟩ := mem_iUnion₂.mp (t hy)
    have a := hV (show y*x⁻¹ ∈ V from xy) x (hI hx) q
    rw [inv_mul_cancel_right] at a
    have d1 := abs_sub_le (d.f (q*y)-d.f y) (d.f (q*x)-d.f x) 0
    simp only [sub_zero] at d1
    exact ⟨x,fin.mem_toFinset.mpr hx,by linarith⟩
  by_contra! h
  have a (i : ℕ) (hi : i ≤ m) : |d.f (q^i)-d.f 1| ≤ i * (2*c*norm U q) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Nat.cast_succ]
      exact (abs_sub_le _ (d.f (q^i)) _).trans (by
        linarith [h _ (before (U:=K) (x:=q) (n:=i) hi),ih (by omega)])
  have w := a m le_rfl
  rw [d.off _ (at_exit z), zero_sub, abs_neg, abs_of_pos d.one] at w
  have wh : d.f 1 < m * (2*c*norm U q) := by
    cases hm : m with
    | zero => rw [hm,Nat.cast_zero,zero_mul] at w;exact False.elim (d.one.not_ge w)
    | succ i =>
      have hi : i < m := by omega
      have g := h _ (before (U:=K) (x:=q) hi)
      have qv := abs_sub_le (d.f (q*q^i)) (d.f (q^i)) (d.f 1)
      rw [← pow_succ',← hm,d.off _ (at_exit z),zero_sub,abs_neg,abs_of_pos d.one] at qv
      rw [← pow_succ',← hm,d.off _ (at_exit z)] at g
      rw [Nat.cast_succ];linarith [a i hi.le]
  have z1 := wh.trans_le (mul_le_mul_of_nonneg_right ml (by positivity))
  exact z1.ne (by change d.f 1 = _ * (2*(d.f 1/(2*j))*(1/(n:ℝ))); field_simp)
end Gleason
