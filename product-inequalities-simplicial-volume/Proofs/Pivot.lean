module

public import Proofs.Defs

@[expose] public section
open Equiv Finset
namespace ProductVolume
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {S P : Finset V} {r : V} {f g : Perm V → ℝ}

def pair (f g : Perm V → ℝ) : ℝ := ∑ σ, f σ * g σ

def shift (i j : V) (f : Perm V → ℝ) := fun σ => f (σ * swap i j)

theorem shift_pair (i j : V) (f g : Perm V → ℝ) :
    pair (shift i j f) g = pair f (shift i j g) := by
  refine Fintype.sum_equiv (Equiv.mulRight (swap i j)) _ _ ?_
  intro σ
  change f (σ * swap i j) * g σ = f (σ * swap i j) * g (σ * swap i j * swap i j)
  rw [mul_assoc, swap_mul_self, mul_one]

theorem pair_left_shift (i j : V) (f g : Perm V → ℝ) :
    pair (shift i j f) (shift i j g) = pair f g :=
  Equiv.sum_comp (Equiv.mulRight (swap i j)) (fun σ => f σ * g σ)

/-- Summation over the allowed new images of one slot. -/
def pivot (P : Finset V) (r : V) (f : Perm V → ℝ) : Perm V → ℝ :=
  fun σ => ∑ i ∈ P, f (σ * swap r i)

/-- Only the image of the distinguished slot can matter within the block. -/
def Reads (P : Finset V) (r : V) (f : Perm V → ℝ) : Prop :=
  ∀ σ τ : Perm V, σ r = τ r → (∀ i ∉ P, σ i = τ i) → f σ = f τ

theorem Face.reads (hf : Face S f) (r : V) : Reads (insert r Sᶜ) r f := by
  intro σ τ h k
  refine hf.localize σ τ ?_
  intro i hi
  by_cases e : i = r
  · exact e.symm ▸ h
  · exact k i (by simp [e, hi])

omit [Fintype V] in
theorem Reads.pivot_local (hf : Reads P r f) (hr : r ∈ P)
    (σ τ : Perm V) (h : ∀ i ∉ P, σ i = τ i) :
    pivot P r f σ = pivot P r f τ := by
  let e := τ⁻¹ * σ
  have fixed (x) (hx : x ∉ P) : e x = x := by simp [e, h x hx]
  have hbij : Set.BijOn e P P := by
    refine ⟨fun x hx => ?_, e.injective.injOn, fun x hx => ?_⟩
    · by_contra he
      exact he (show e x ∈ P from e.injective (fixed (e x) he) |>.symm ▸ hx)
    · refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      by_contra hn
      have ex := fixed _ hn
      rw [e.apply_symm_apply] at ex
      exact hn (ex ▸ hx)
  refine Finset.sum_bij' (fun i _ => e i) (fun i _ => e.symm i) (fun _ hi => hbij.mapsTo hi) (fun i hi => ?_) (fun i _ => e.symm_apply_apply i)
    (fun i _ => e.apply_symm_apply i) ?_
  · obtain ⟨x, hx, ex⟩ := hbij.surjOn hi
    rwa [← ex, e.symm_apply_apply]
  · intro i hi
    refine hf _ _ (by simp [e]) ?_
    intro x hx
    have xi : x ≠ i := ne_of_mem_of_not_mem hi hx |>.symm
    have xr : x ≠ r := ne_of_mem_of_not_mem hr hx |>.symm
    have xe : x ≠ e i := ne_of_mem_of_not_mem (show e i ∈ P from hbij.mapsTo hi) hx |>.symm
    simpa [Perm.mul_apply, swap_apply_of_ne_of_ne xr xi, swap_apply_of_ne_of_ne xr xe] using h x hx

omit [Fintype V] in
theorem Reads.pivot_swap (hf : Reads P r f) (hr : r ∈ P) (i j : V) (hi : i ∈ P)
    (hj : j ∈ P) : shift i j (pivot P r f) = pivot P r f := by
  ext σ
  refine hf.pivot_local hr _ _ ?_
  intro x hx
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne
    (ne_of_mem_of_not_mem hi hx).symm (ne_of_mem_of_not_mem hj hx).symm]

theorem pivot_pair (hg : ∀ i ∈ P, shift r i g = g) :
    pair (pivot P r f) g = P.card * pair f g := by
  unfold pair pivot
  simp_rw [sum_mul]
  rw [sum_comm]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_congr rfl fun i hi => (shift_pair r i f g).trans (by rw [hg i hi]; rfl)

theorem pivot_moment (hf : Reads P r f) (hr : r ∈ P) :
    pair (pivot P r f) (pivot P r f) = P.card * ∑ i ∈ P, pair f (shift r i f) := by
  rw [pivot_pair (fun i hi => hf.pivot_swap hr r i hr hi)]
  congr 1
  unfold pair pivot shift
  simp_rw [mul_sum]
  exact sum_comm

/-- Autocorrelation is unchanged when conjugating a swap by a
permutation acting on the vector by a sign. -/
theorem corr_conj (τ : Perm V) (x y : V) (e : ℝ)
    (he : e * e = 1) (hf : ∀ σ, f (σ * τ) = e * f σ) :
    pair f (shift x y f) = pair f (shift (τ x) (τ y) f) := by
  rw [show pair f (shift x y f) = ∑ σ, f (σ * τ) * f (σ * τ * swap x y) from
    (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f σ * f (σ * swap x y))).symm]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, mul_swap_eq_swap_mul, ← mul_assoc, hf, hf, mul_mul_mul_comm, he, one_mul]
  rfl

theorem Reads.uniform (hf : Reads P r f) {i j : V} (hi : i ∈ P) (hj : j ∈ P)
    (ir : i ≠ r) (jr : j ≠ r) :
    pair f (shift r i f) = pair f (shift r j f) := by
  have inv (σ : Perm V) : f (σ * swap i j) = 1 * f σ := by
    rw [one_mul]
    refine hf _ _ (by rw [Perm.mul_apply, swap_apply_of_ne_of_ne ir.symm jr.symm]) ?_
    intro x hx
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne
      (ne_of_mem_of_not_mem hi hx).symm (ne_of_mem_of_not_mem hj hx).symm]
  simpa [swap_apply_of_ne_of_ne ir.symm jr.symm] using
    corr_conj (swap i j) r i 1 (by norm_num) inv

theorem Face.corr (hf : Face S f) (hr : r ∈ S) (j : V) (hj : j ∉ S) :
    S.card * pair f (shift r j f) = pair f f := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc
    _ = ∑ i ∈ S, pair f (shift i j f) := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h : r = i
      · rw [h]
      simpa [swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hr hj).symm
        (ne_of_mem_of_not_mem hi hj).symm] using
        corr_conj (swap r i) r j (-1) (by norm_num) (fun σ => by simpa using hf.alt σ r i hr hi h)
    _ = _ := by
      unfold pair shift
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => ?_
      rw [← mul_sum, hf.closed σ j hj]

theorem Face.energy (hf : Face S f) (hr : r ∈ S) :
    S.card * pair (pivot (insert r Sᶜ) r f) (pivot (insert r Sᶜ) r f) =
    (insert r Sᶜ).card * (Fintype.card V : ℝ) * pair f f := by
  rw [pivot_moment (hf.reads r) (mem_insert_self _ _), mul_left_comm, Finset.mul_sum,
    sum_insert (by simpa using hr)]
  have he : shift r r f = f := by ext σ; unfold shift; rw [show swap r r = (1 : Perm V) by simp; rfl, mul_one]
  rw [he, sum_congr rfl (fun i (hi : i ∈ Sᶜ) => hf.corr hr i (mem_compl.mp hi)), sum_const,
    nsmul_eq_mul, ← add_mul, ← Nat.cast_add, card_add_card_compl, mul_assoc]

end
end ProductVolume
