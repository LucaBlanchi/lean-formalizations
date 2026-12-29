module

public import Proofs.Telescope
public import Proofs.Mean

@[expose] public section

namespace ZeroSeminorm.Shear

open Diagonal Finset
noncomputable section

variable {D : Type} [Group D] {n : ℕ} (m : Mean)

def average (f : C D n) : C (Base D) n := fun t => m.avg (fun k => f (rho k ∘ t))

theorem average_inv {f : C D n} (hi : invariant f) : invariant (average m f) := by
  intro g t
  apply congrArg m.avg
  funext k
  have he : rho k ∘ (fun i => g*t i) = fun i => rho k g * (rho k ∘ t) i := by
    funext; simp
  rw [he,hi]

theorem average_diff (f : C D n) : d (average m f) = average m (d f) := by
  funext t
  let g (i : Fin (n+1)) (k : ℤ) := f (face (rho k ∘ t) i)
  have he : (fun k => d f (rho k ∘ t)) = ∑ i, sign i • g i := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,d,g]
  conv_rhs => unfold average;rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem average_shift {f : C D n} {M : ℝ} (hb : supBound f M) (l : ℤ) (t : Fin n → Base D) :
    average m f (stage l ∘ t) = average m f t := by
  have he (k : ℤ) : rho k ∘ (stage l ∘ t) = rho (k - -l) ∘ t := by
    funext i; simp [shear]
  unfold average
  simp only [he]
  exact m.invariant (fun k => f (rho k ∘ t)) M (fun _ => hb.2 _) (-l)

def inflate (f : C D n) : C (Over D) n := fun t => average m f (before D ∘ t)

theorem inflate_inv {f : C D n} {M} (hi : invariant f) (hb : supBound f M) :
    invariant (inflate m f) := by
  intro g t
  have he : before D ∘ (fun i => g*t i) =
      fun i => g.left * (stage g.right.toAdd ∘ (before D ∘ t)) i := rfl
  rw [inflate,he,average_inv m hi,average_shift m hb];rfl

theorem invariant_primitive {b : C D 3} (hi : invariant b) {M : ℝ} (hb : supBound (d b) M) :
    ∃ B : C (Over D) 3, invariant B ∧ d B = inflate m (d b) := by
  let B := average m b
  let Δ : C (Base D) 3 := fun t => B (stage 1 ∘ t) - B t
  have hB : invariant B := average_inv m hi
  have hin : invariant Δ := by
    intro g t
    have hh : stage 1 ∘ (fun i => g*t i) = fun i => stage 1 g * (stage 1 ∘ t) i := by
      funext i; simp
    unfold Δ
    rw [hh,hB,hB]
  have hδ : d Δ = 0 := by
    funext t
    simp only [d,Δ,mul_sub,sum_sub_distrib]
    change d (average m b) (stage 1 ∘ t) - d (average m b) t = 0
    rw [average_diff,average_shift m hb,sub_self]
  have hg (t) : Δ (ground D ∘ t) = 0 := sub_self _
  obtain ⟨r,hr⟩ := primitive_exists Δ hin hδ hg
  refine ⟨adjusted B r,invariant_adjusted B hB r hr,?_⟩
  funext t
  rw [d_adjusted,inflate,← average_diff]

def operator (n : ℕ) : Bar.Co D n →ₗ[ℝ] Bar.Co (Over D) n where
  toFun f := Bar.fromTuple (inflate m (eval f)) ‖f‖ (fun _ =>
    m.contract _ _ (fun _ => Bar.gen_bound f _))
  map_add' f g := by
    apply Chain.ext
    intro x
    simp only [Bar.fromTuple,Chain.extend_basis,add_apply]
    exact map_add m.avg _ _
  map_smul' c f := by
    apply Chain.ext
    intro x
    simp only [Bar.fromTuple,Chain.extend_basis,smul_apply,RingHom.id_apply]
    exact map_smul m.avg c _

theorem operator_eval (f : Bar.Co D n) : eval (operator m n f) = inflate m (eval f) := by
  have hi : invariant (eval f) := fun a t => by simp [eval,Bar.gen_inv]
  have hb : supBound (eval f) ‖f‖ := ⟨norm_nonneg _,Bar.gen_bound f⟩
  exact funext fun _ => Bar.fromTuple_gen (f:=inflate m (eval f))
    (M:=‖f‖) (hf:=fun t => m.contract _ _ (fun k => Bar.gen_bound f (rho k ∘ (before D ∘ t))))
    (inflate_inv m hi hb) _

theorem operator_bound (f : Bar.Co D n) : ‖operator m n f‖ ≤ ‖f‖ := by
  apply Bar.norm_of_gens _ (norm_nonneg _)
  intro x
  change ‖eval (operator m n f) x‖ ≤ _
  rw [operator_eval]
  exact m.contract _ _ (fun _ => Bar.gen_bound f _)

theorem operator_restrict (f : Bar.Co D n) (x : Bar.C D n) :
    operator m n f (Bar.induced (into D) n x) = f x := by
  have h : (operator m n f).comp (Bar.induced (into D) n) = f := by
    apply Bar.gen_ext
    intro t
    rw [ContinuousLinearMap.comp_apply,Bar.induced_gen]
    change eval (operator m n f) _ = _
    rw [operator_eval]
    have he (k : ℤ) : rho k ∘ (before D ∘ (into D ∘ t)) = t := by funext; rfl
    unfold inflate average
    simp only [he]
    exact m.const _
  exact DFunLike.congr_fun h x

theorem operator_exact {f : Bar.Co D 3} (h : f ∈ Exact (Bar.bd D 2)) :
    operator m 3 f ∈ Exact (Bar.bd (Over D) 2) := by
  obtain ⟨v,hv⟩ := h
  let b : C D 3 := fun t => v (Bar.gen t)
  have hi : invariant b := fun a t => by simp [b,Bar.gen_inv]
  have he : d b = eval f := by
    funext t
    rw [eval,← hv,Bar.bd_gen,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  have hb : supBound (d b) ‖f‖ := he.symm ▸ (show supBound (eval f) ‖f‖ from
    ⟨norm_nonneg _,Bar.gen_bound f⟩)
  obtain ⟨B,hB,hB'⟩ := invariant_primitive m hi hb
  exact exact_packed hB (by rw [hB',he,operator_eval])

end
end ZeroSeminorm.Shear
