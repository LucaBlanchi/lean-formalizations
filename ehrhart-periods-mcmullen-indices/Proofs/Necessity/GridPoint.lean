module
public import Proofs.Necessity.Support

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {ι : Type} {P F S : Set (ι → ℝ)}
  {x y z : ι → ℝ} {D : ℕ} {f : (ι → ℝ) →ₗ[ℝ] ℝ}
variable {r h k : ℕ}

def Hits (P : Set (ι → ℝ)) (h : ℕ) : Prop := ∃ x ∈ P, Grid ((h:ℝ) • x)

theorem enlarge {h D : ℕ} (a : Grid ((D:ℝ) • x)) (e : D ∣ h) : Grid ((h:ℝ) • x) := by
  obtain ⟨k,rfl⟩ := e
  rw [Nat.cast_mul,mul_comm,mul_smul]
  exact a.mul _

theorem hits_add (hp : Convex ℝ P) (hr : 0 < r) (u : Hits P r) (v : Hits P D) :
    Hits P (r+D) := by
  obtain ⟨x,hx,gx⟩ := u
  obtain ⟨y,hy,gy⟩ := v
  let c : ℝ := r + (D:ℝ)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨_,hp hx hy (a:=r/c) (b:=D/c) (by positivity) (by positivity)
    (by rw [← add_div,div_self hc.ne']),?_⟩
  rw [Nat.cast_add]
  change Grid (c • _)
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne']
  exact gx.add gy

theorem mean {V : Finset (ι → ℝ)} (hp : P = convexHull ℝ (V:Set (ι → ℝ)))
    (hv : ∀ x ∈ V, Grid ((D:ℝ) • x)) (hne : P.Nonempty) :
    ∃ x ∈ P, patch P x = P ∧ Grid (((D*V.card:ℕ):ℝ) • x) ∧ 0 < V.card := by
  have hn : V.Nonempty := by
    by_contra he
    simp [hp,not_nonempty_iff_eq_empty.mp he] at hne
  have ht := card_pos.mpr hn
  have hc : (0:ℝ) < V.card := by exact_mod_cast ht
  let x := ∑ z ∈ V, (V.card:ℝ)⁻¹ • z
  have cv : Convex ℝ P := hp ▸ convex_convexHull _ _
  have sub : ∀ z ∈ V, z ∈ P := by rw [hp];exact fun _ hz => subset_convexHull ℝ _ hz
  have hw : ∑ _ ∈ V,(V.card:ℝ)⁻¹ = 1 := by simp [hc.ne']
  have hx : x ∈ P := cv.sum_mem (fun _ _ => by positivity) hw sub
  refine ⟨x,hx,Set.Subset.antisymm (fun _ h => h.1) ?_,?_,ht⟩
  · have h : (V:Set (ι → ℝ)) ⊆ patch P x := fun z hz =>
      positive_patch cv sub (fun _ _ => by positivity) hw rfl hz (by positivity)
    exact (show P ⊆ convexHull ℝ (V:Set (ι → ℝ)) from hp.le).trans
      (convexHull_min h (patch_face cv hx).2.1)
  · unfold x
    rw [Nat.cast_mul,mul_smul,← smul_sum,smul_inv_smul₀ hc.ne',smul_sum]
    suffices ∀ s ⊆ V, Grid (∑ z ∈ s, (D:ℝ) • z) from this V Subset.rfl
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Grid.zero]
    | @insert i t hi ih =>
      rw [insert_subset_iff,sum_insert hi]
      intro h
      exact (hv i h.1).add (ih h.2)

end EhrhartCaps.Nec
