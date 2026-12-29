module
public import Proofs.Kernel
public import Mathlib.GroupTheory.CoprodI

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

open Monoid.CoprodI

abbrev Free (m : ℕ) (G : Type) [Group G] := Monoid.CoprodI (fun _ : Fin m => G)
def embed {m : ℕ} (i : Fin m) : G →* Free m G := of (M := fun _ => G) (i := i)
def copies (m : ℕ) (S : I → G) (p : Fin m × I) : Free m G := embed p.1 (S p.2)
variable {m : ℕ}

omit [Fintype I] in
theorem copies_mark (h : Mark S) (m : ℕ) : Mark (copies m S) := by
  have he (i : Fin m) : Injective (embed (G := G) i) :=
    of_injective (M := fun _ : Fin m => G) i
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    change embed i (S a) = embed j (S b) at e
    by_cases hij : i = j
    · subst j
      rw [h.inj (he i e)]
    let r : Free m G →* G := lift (M := fun _ : Fin m => G)
      (fun k => if i = k then MonoidHom.id G else 1)
    have ht := congrArg r e
    simp [r,embed,lift_of,hij,h.nontriv] at ht
  · rintro ⟨i,a⟩ e
    exact h.nontriv a (he i (e.trans (map_one _).symm))
  · rintro ⟨i,a⟩
    simp [copies,← map_mul,h.square]
  · apply top_unique
    intro x _
    let H := Subgroup.closure (range (copies m S))
    change x ∈ H
    induction x using induction_left with
    | one => exact H.one_mem
    | @mul i g x ih =>
      have sub : Subgroup.closure (range S) ≤ H.comap (embed i) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨a,rfl⟩
        exact Subgroup.subset_closure (k := range (copies m S)) ⟨(i,a),rfl⟩
      exact H.mul_mem (sub (show g ∈ Subgroup.closure (range S) by rw [h.gen]; trivial)) (ih trivial)

abbrev Path (m : ℕ) (G : Type) [Group G] := Word (fun _ : Fin m => G)

def weight (H : G → ℝ) (w : Path m G) :=
  (w.toList.map (fun p => H (p.2)⁻¹ / H 1)).prod

theorem weight_pos {H : G → ℝ} (hp : ∀ g, 0 < H g) (w : Path m G) : 0 < weight H w := by
  apply List.prod_pos
  intro a ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact div_pos (hp _) (hp _)

theorem weight_pair {H : G → ℝ} (hp : ∀ g, 0 < H g) {i : Fin m}
    (p : Word.Pair (fun _ : Fin m => G) i) :
    weight H (Word.rcons p) = H (p.head)⁻¹ / H 1 * weight H p.tail := by
  unfold Word.rcons
  split
  · rename_i e; simp [e,(hp 1).ne']
  · rfl

theorem weight_head {H : G → ℝ} (hp : ∀ g, 0 < H g) (i : Fin m) (w : Path m G) :
    weight H w = H ((Word.equivPair i w).head)⁻¹ / H 1 * weight H (Word.equivPair i w).tail := by
  simpa only [← Word.equivPair_symm,Equiv.symm_apply_apply] using weight_pair hp (Word.equivPair i w)

theorem weight_step {H : G → ℝ} (hp : ∀ g, 0 < H g) {b : ℝ}
    (hh : ∀ g, b * H g = mass g + adj S H g) (i : Fin m) (w : Path m G) :
    (∑ a, weight H (embed i (S a)⁻¹ • w)) =
      b * weight H w - mass ((Word.equivPair i w).head)⁻¹ / H 1 * weight H (Word.equivPair i w).tail := by
  rw [weight_head hp i w]
  let p := Word.equivPair i w
  have aux (a : I) : weight H (embed i (S a)⁻¹ • w) =
      H ((p.head)⁻¹ * S a) / H 1 * weight H p.tail := by
    unfold embed
    rw [Word.of_smul_def,weight_pair hp]
    simp [p]
  simp_rw [aux]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change adj S H (p.head)⁻¹ / H 1 * _ = _
  rw [eq_sub_of_add_eq' (hh (p.head)⁻¹).symm]
  dsimp only [p]
  ring

theorem free_upper {t l : ℝ} (hm : Mark S) (hl : Bound S l) (ht : 0 < t) (h : l*t < 1)
    (m : ℕ) [NeZero m] :
    Super (copies m S) (m/t - (m-1:ℝ) / res S t 1) := by
  let H := res S t
  have hp := res_pos hm hl ht h
  let f : Free m G → ℝ := fun x => weight H (x⁻¹ • (Word.empty : Path m G))
  refine ⟨f,fun x => weight_pos hp _,?_⟩
  intro x
  let w := x⁻¹ • (Word.empty : Path m G)
  let k := w.fstIdx.getD 0
  have hs (i : Fin m) : (∑ a, f (x * copies m S (i,a))) ≤
      t⁻¹ * f x - (if k = i then 0 else f x / H 1) := by
    have e (a : I) : f (x * copies m S (i,a)) = weight H (embed i (S a)⁻¹ • w) := by
      simp only [f,w,copies,mul_inv_rev,map_inv,mul_smul]
    simp_rw [e]
    rw [weight_step hp (res_eq hm hl ht h)]
    apply sub_le_sub_left
    split
    · exact mul_nonneg (div_nonneg (nn S 0 _) (hp 1).le) (weight_pos hp _).le
    · rename_i hn
      have hw : w.fstIdx ≠ some i := fun e => hn (by simp [k,e])
      rw [Word.equivPair_eq_of_fstIdx_ne hw]
      change weight H w / H 1 ≤ mass (1:G)⁻¹ / H 1 * weight H w
      simp [mass,div_eq_mul_inv,mul_comm]
  rw [adj,Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum (fun i _ => hs i)) (le_of_eq ?_)
  have eq (i : Fin m) : (if k = i then 0 else f x / H 1) =
      f x / H 1 - (if k = i then f x / H 1 else 0) := by split <;> simp
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,H]
  ring

end
end SpectralRadii.Walk
