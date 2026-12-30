module
public import Proofs.Necessity.GridPoint
public import Proofs.Necessity.Subface
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {r h k : ℕ}

theorem late (hp : Polytope P D) (hne : P.Nonempty) (hd : 0 < D) (hr : 0 < r)
    (h : Meets P r) : ∀ᶠ k : ℕ in atTop, Hits P (r+k*D) := by
  obtain ⟨y,hy,gy⟩ := h
  have cv := hp.convex
  obtain ⟨V,hV,hv⟩ := hp
  obtain ⟨x,hx,e,gx,ht⟩ := mean hV hv hne
  obtain ⟨c,hc,g⟩ := in_patch cv hx (y:=y) (e.symm ▸ hy)
  obtain ⟨n,hn⟩ := exists_nat_gt ((r:ℝ)/c)
  let N := n * V.card
  let R := r + N*D
  have le : n ≤ R := by
    have := Nat.le_mul_of_pos_right n ht
    have := this.trans (Nat.le_mul_of_pos_right N hd)
    exact this.trans (Nat.le_add_left _ _)
  have pos : 0 < R := by unfold R;omega
  have rr : 0 < (R:ℝ) := by positivity
  have a : (r:ℝ)/R ≤ c := by
    rw [div_le_iff₀ rr,mul_comm]
    exact ((div_lt_iff₀ hc).mp (hn.trans_le (by exact_mod_cast le))).le
  have hh : Hits P R := by
    refine ⟨_,(g _ (by positivity) a).1,?_⟩
    have ge : Grid (((N*D:ℕ):ℝ) • x) := enlarge gx ⟨n,by unfold N; ring⟩
    rw [smul_add,smul_smul,mul_div_cancel₀ _ rr.ne',show (R:ℝ) = (r:ℝ) + ((N*D:ℕ):ℝ) by simp [R],
      add_smul,smul_sub]
    convert ge.add gy using 1
    abel
  have hv' : Hits P D := by
    obtain ⟨v,hv'⟩ := card_pos.mp ht
    exact ⟨v,by rw [hV]; exact subset_convexHull ℝ _ hv',hv v hv'⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  induction k, hk using Nat.le_induction with
  | base => exact hh
  | succ k _ ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact hits_add cv (by omega) ih hv'

theorem finite_faces (hp : Polytope P D) : {F | Face P F}.Finite := by
  obtain ⟨V,rfl,hV⟩ := hp
  refine (V.powerset.finite_toSet.image (fun (S : Finset (ι → ℝ)) => convexHull ℝ (S:Set (ι → ℝ)))).subset ?_
  intro F hf
  change Face (convexHull ℝ (V:Set (ι → ℝ))) F at hf
  let T := V.filter (· ∈ F)
  refine ⟨T,mem_powerset.mpr (filter_subset _ _),Set.Subset.antisymm
    (convexHull_min (fun z hz => (mem_filter.mp hz).2) hf.2.1) ?_⟩
  intro x hx
  exact Face.trim hf (convex_convexHull _ _) (convex_convexHull _ _) (subset_convexHull ℝ _)
    (fun z hz hz' => subset_convexHull ℝ (T:Set (ι → ℝ)) (mem_filter.mpr ⟨hz,hz'⟩))
    x (hf.2.2.subset hx) hx

theorem simultaneous [Fintype ι] {m : ℕ → ℕ} {j : ℕ} (hp : Polytope P D) (hd : 0 < D)
    (hi : Indices m P) (hj : j ≤ Fintype.card ι) (hm : 0 < m j) :
    ∃ k : ℕ, ∀ F, Face P F → j ≤ dim F → Hits F (m j+k*D) := by
  apply Eventually.exists (f:=atTop)
  apply (eventually_all_finite (finite_faces hp) (p:=fun F k => j ≤ dim F → Hits F (m j+k*D))).mpr
  intro F hf
  change Face P F at hf
  by_cases le : j ≤ dim F
  · exact (late (face_poly hp hf) hf.1 hd hm (meets_up hp hi hj hm hf le)).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (le h).elim

end EhrhartCaps.Nec
