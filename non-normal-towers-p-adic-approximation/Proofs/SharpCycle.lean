module

public import Proofs.SharpField
public import Proofs.UniformLimit

/-! Mapping tori on bouquets of 2-spheres. The transpose of the integral
matrix represents the map on homology. Degree two cochains on the cyclic
cover are vectors at each sheet, with no coboundaries. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Matrix Filter Topology

variable {V K : Type} [Field K] [AddCommGroup V] [Module K V]

def cyclicKer (T : Module.End K V) (m : ℕ) : Submodule K (ZMod m → V) where
  carrier := {x | ∀ i, x (i+1) = T (x i)}
  add_mem' := fun hx hy i => by rw [Pi.add_apply,Pi.add_apply,map_add,hx i,hy i]
  smul_mem' := fun a _ hx i => by rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx i]
  zero_mem' := fun _ => (map_zero T).symm

lemma cyclic_eval (T : Module.End K V) (m : ℕ) (x : cyclicKer T m) (a : ℕ) :
    x.val (a:ZMod m) = (T^a) (x.val 0) := by
  induction a with
  | zero => rw [Nat.cast_zero,pow_zero];rfl
  | succ a ih =>
    rw [Nat.cast_succ,x.property,ih,pow_succ',Module.End.mul_apply]

def cyclicEquiv (T : Module.End K V) (m : ℕ) [NeZero m] :
    cyclicKer T m ≃ₗ[K] LinearMap.ker (T^m-1) := by
  let f : cyclicKer T m →ₗ[K] LinearMap.ker (T^m-1) :=
    { toFun := fun x => ⟨x.val 0,by
        rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero,
          ←cyclic_eval T m x,ZMod.natCast_self]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    have e : x.val 0 = y.val 0 := congrArg Subtype.val he
    apply Subtype.ext
    funext i
    rw [←ZMod.natCast_zmod_val i,cyclic_eval,cyclic_eval,e]
  · rintro ⟨y,hy⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at hy
    let x := fun i : ZMod m => (T^i.val) y
    have hx : x ∈ cyclicKer T m := by
      intro i
      change (T^(i+1).val) y = T ((T^i.val) y)
      have h : (i+1).val = (i.val+1)%m := by
        convert ZMod.val_natCast m (i.val+1) using 1
        rw [Nat.cast_succ,ZMod.natCast_zmod_val]
      rw [h,←Module.End.mul_apply,←pow_succ']
      by_cases he : i.val+1 = m
      · rw [he,Nat.mod_self,pow_zero,hy];rfl
      · have hl := ZMod.val_lt i
        rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change (T^(0:ZMod m).val) y = y
    rw [ZMod.val_zero,pow_zero];rfl

def bouquetBetti {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :=
  finrank (ZMod ℓ) (cyclicKer (reduceMatrix M ℓ).mulVecLin m)

lemma bouquet_eq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (m : ℕ) [NeZero m] : bouquetBetti M ℓ m = nullity M ℓ m := by
  unfold bouquetBetti nullity
  rw [(cyclicEquiv _ m).finrank_eq,show (reduceMatrix M ℓ ^ m).mulVecLin =
    (reduceMatrix M ℓ).mulVecLin ^ m from Matrix.toLin'_pow _ _]

theorem sharp_cycle_proof {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime] (ne : ℓ ≠ p) (d : ℕ) :
    ∃ M : Matrix (Fin (sizeAt p ℓ d)) (Fin (sizeAt p ℓ d)) ℤ,
      (∀ n : ℕ, bouquetBetti M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0) ∧
      Tendsto (fun n => (bouquetBetti M ℓ (p^n) : ℤ_[p])) atTop (𝓝 (sizeAt p ℓ d : ℤ_[p])) ∧
      ∀ a : ℕ, (p:ℤ_[p])^a ∣ (bouquetBetti M ℓ (p^d):ℤ_[p]) - sizeAt p ℓ d ↔
        p^a ∣ sizeAt p ℓ d := by
  obtain ⟨M,h⟩ := sharp_field_proof ne d
  have he (n : ℕ) : bouquetBetti M ℓ (p^n) = if d < n then sizeAt p ℓ d else 0 := by
    have : NeZero (p^n) := ⟨(pow_pos hp.out.pos _).ne'⟩
    rw [bouquet_eq,h]
  refine ⟨M,he,tendsto_const_nhds.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop d] with i hi
    rw [he,ite_eq_left hi]
  · intro a
    rw [he,ite_eq_right (lt_irrefl d),Nat.cast_zero,zero_sub,dvd_neg]
    rw [←Ideal.mem_span_singleton,←PadicInt.norm_le_pow_iff_mem_span_pow,←sub_zero
      (sizeAt p ℓ d : ℤ_[p]),←dist_eq_norm,←precision_iff,map_natCast,map_zero,
      ZMod.natCast_eq_zero_iff]

end NonNormalTower
