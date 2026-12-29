module
public import Proofs.Primitive

@[expose] public section
noncomputable section
namespace WordTests
open Finset Function
open scoped Classical
variable {G H : Type} [Group G] [Group H] {s r : ℕ}

theorem pre_injective (p : G →* H) (hp : Surjective p) : Injective (pre p) :=
  LeftInverse.injective (post_pre p hp)

theorem pre_mono_iff (p : G →* H) (hp : Surjective p) (A B : Normal H) :
    pre p A ≤ pre p B ↔ A ≤ B := by
  refine ⟨fun h y hy => ?_,pre_le p⟩
  obtain ⟨x,rfl⟩ := hp y
  exact (show (pre p A).val ≤ (pre p B).val from h) (show x ∈ (pre p A).val from hy)

theorem pre_image (p : G →* H) (hp : Surjective p) [Fintype (Normal G)] [Fintype (Normal H)]
    (N : Normal H) : (over N).image (pre p) = over (pre p N) := by
  ext K
  rw [mem_image,mem_over]
  constructor
  · rintro ⟨M,hM,rfl⟩; exact pre_le _ (mem_over.mp hM)
  intro h
  have he : pre p (post p hp K) = K := by
    apply Subtype.ext
    rw [pre_post,sup_eq_left.mpr ((above_ker p N).trans h)]
  exact ⟨_,mem_over.mpr ((pre_mono_iff p hp N _).mp (by rwa [he])),he⟩

theorem pre_down (N : Normal G) : pre (down N) ⊥ = N := by
  apply Subtype.ext; ext g
  exact (down_one N g)

theorem pre_iso (e : G ≃* H) : pre e.toMonoidHom ⊥ = ⊥ := by
  apply Subtype.ext; ext g
  change e g = 1 ↔ g = 1
  rw [← map_one e,e.injective.eq_iff]

variable [Finite G] [Finite H]

omit [Finite G] [Finite H] in
theorem part_pre [Fintype (Normal G)] [Fintype (Normal H)] (p : G →* H)
    (hp : Surjective p) (N : Normal H) (x : Fin r → G) :
    part N (lift r p x) = part (pre p N) x := by
  apply invert (f := fun K => part K (lift r p x)) (g := fun K => part (pre p K) x) _ N
  intro K
  rw [decompose,mass_pre p hp,← decompose,← pre_image p hp,
    sum_image (pre_injective p hp).injOn]

def coeff (N : Normal G) (w : Words s r) : ℝ := by
  letI := Fintype.ofFinite (Normal G)
  exact avg fun x : Fin s → G => part N (lift r (FreeGroup.lift x) w)

omit [Finite G] [Finite H] in
theorem eval_comp (p : G →* H) (x : Fin s → G) (w : Words s r) :
    lift r (FreeGroup.lift (lift s p x)) w = lift r p (lift r (FreeGroup.lift x) w) := by
  have e : FreeGroup.lift (lift s p x) = p.comp (FreeGroup.lift x) := by
    apply FreeGroup.ext_hom; intro i
    rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of]; rfl
  rw [e]; rfl

theorem coeff_pre (p : G →* H) (hp : Surjective p) (N : Normal H) (w : Words s r) :
    coeff N w = coeff (pre p N) w := by
  let := Fintype.ofFinite (Normal G)
  let := Fintype.ofFinite (Normal H)
  unfold coeff
  rw [← uniform _ (lift_onto hp s)]
  apply avg_congr
  intro x
  rw [eval_comp,part_pre p hp]

theorem coeff_iso {M : Normal H} {N : Normal G} (e : Factor N ≃* Factor M) (w : Words s r) :
    coeff N w = coeff M w := by
  have h := coeff_pre e.toMonoidHom e.surjective ⊥ w
  rw [pre_iso,coeff_pre (down N) (down_onto N),coeff_pre (down M) (down_onto M),
    pre_down,pre_down] at h
  exact h.symm

theorem supported (N : Normal G) (w : Words s r) (h : coeff N w ≠ 0) : Visible r (Factor N) := by
  let := Fintype.ofFinite (Normal G)
  by_contra hn
  apply h
  unfold coeff
  have hh (x : Fin r → G) : part N x = 0 := by
    by_contra hx; exact hn (part_visible N x hx)
  simp [hh]

theorem coeff_total (G : Type) [Group G] [Finite G] (w : Words s r) :
    total (fun N : Normal G => coeff N w) = power r G * prob G w := by
  let := Fintype.ofFinite (Normal G)
  unfold coeff
  rw [← avg_total_comm (fun x N => part N (lift r (FreeGroup.lift x) w))]
  unfold prob
  rw [← mul_avg]
  apply avg_congr
  intro x
  rw [total_sum,show (univ : Finset (Normal G)) = over ⊥ by ext; simp,decompose,← coset_mass]
  have e (y : Fin r → (⊥ : Normal G).val) : embed r ⊥ y = 1 :=
    funext fun i => (y i).property
  simp [e]

end WordTests
