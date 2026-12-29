module

public import Proofs.Charts
public import Proofs.Bridge

@[expose] public section

namespace ZeroSeminorm.Obstruction

open Digits SemidirectProduct Multiplicative
open scoped Classical commutatorElement

variable {E : Type} [Group E]

def relocate (v : FTwo) (j : ℤ) := (FreeGroup.of true)^j * v * ((FreeGroup.of true)^j)⁻¹

def transmit (v : FTwo) : ℕ → FTwo
  | 0 => 1
  | m+1 => transmit v m * relocate v m

/-- Fixed words, chosen before the source group and its peripheral pairs. -/
def word (n : ℕ) : FTwo :=
  transmit ⁅FreeGroup.of false,relocate (FreeGroup.of false) (5^n)⁆ ((5:ℤ)^(n+1)).toNat

theorem relocate_apply (π : FTwo →* Wreath E)
    (hs : π (FreeGroup.of true) = inr (ofAdd 1)) (v : FTwo) (f : ℤ → E)
    (hv : π v = inl f) (j : ℤ) :
    π (relocate v j) = inl (shift E (ofAdd j) f) := by
  rw [relocate,map_mul,map_mul,map_inv,map_zpow,hs,hv,← map_zpow,← ofAdd_zsmul,
    smul_eq_mul,mul_one,inl_aut,map_inv]

theorem transmit_apply (π : FTwo →* Wreath E)
    (hs : π (FreeGroup.of true) = inr (ofAdd 1)) (v : FTwo) (f : ℤ → E)
    (hv : π v = inl f) (n : ℕ) : π (transmit v n) = inl (block f n) := by
  induction n with
  | zero => rw [transmit,block,map_one,map_one]
  | succ n ih => rw [transmit,map_mul,ih,relocate_apply π hs _ f hv,block,map_mul]

theorem word_apply (π : FTwo →* Wreath E)
    (hs : π (FreeGroup.of true) = inr (ofAdd 1)) (z t : ℕ → E)
    (hf : π (FreeGroup.of false) = inl (letters 5 le_rfl z t)) (n : ℕ) :
    π (word n) = diagonal E ⁅t n,z n⁆ := by
  let f := letters 5 le_rfl z t
  let v := ⁅f,shift E (ofAdd (5^n)) f⁆
  have hv : π ⁅FreeGroup.of false,relocate (FreeGroup.of false) (5^n)⁆ = inl v := by
    simp only [v,commutatorElement_def,map_mul,map_inv,relocate_apply π hs _ f hf,hf]
    rfl
  let m := (5:ℤ)^(n+1)
  have hm : 0 < m := pow_pos (by decide) _
  have he : block v m.toNat = fun _ => ⁅t n,z n⁆ := by
    funext j
    rw [block_eval (v := v) (p := position 5 n) (a := ⁅t n,z n⁆) hm
      (fun q => pulse 5 le_rfl z t q n) j m.toNat (by omega),Int.toNat_of_nonneg hm.le,
      ite_eq_left (Int.emod_lt_of_pos _ hm)]
  rw [word,transmit_apply π hs _ v hv,he]
  rfl

open Shear

theorem coded (g : ℕ → E) (hg : Function.Surjective g) :
    ∃ K : Type, ∃ _ : Group K, ∃ π : FTwo →* K, Function.Surjective π ∧
    ∃ j : E →* K, Function.Injective j ∧ Nonempty (Bridge j) ∧ ∀ n : ℕ, π (word n) = j (g n) := by
  let z : ℕ → Over E := fun n => inl (letter (g n))
  let t : ℕ → Over E := fun _ => step E
  let f : Bool → Wreath (Over E) :=
    fun i => if i then inr (ofAdd 1) else inl (letters 5 le_rfl z t)
  let π := FreeGroup.lift f
  have hs : π (FreeGroup.of true) = inr (ofAdd 1) := FreeGroup.lift_apply_of
  have hf : π (FreeGroup.of false) = inl (letters 5 le_rfl z t) := FreeGroup.lift_apply_of
  let diag := (diagonal (Over E)).comp (into E)
  have he (n) : π (word n) = diag (g n) := by
    rw [word_apply π hs z t hf n]
    exact congrArg (diagonal _) (realize (g n))
  let j := diag.codRestrict π.range (fun x => by
    obtain ⟨n,rfl⟩ := hg x
    exact ⟨word n,he n⟩)
  have hj : Function.Injective j := by
    intro x y he'
    exact congrArg (fun w : π.range => rho 0 (w.val.left 0).left) he'
  refine ⟨π.range,inferInstance,π.rangeRestrict,π.rangeRestrict_surjective,j,hj,?_,
    fun n => Subtype.ext (he n)⟩
  have h' : ∀ x, π x ∈ generated 5 le_rfl z t := by
    intro x
    induction x using FreeGroup.induction_on with
    | one => exact (map_one π).symm ▸ (generated 5 le_rfl z t).one_mem
    | of i =>
      cases i
      · rw [hf];exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · rw [hs];exact Subgroup.subset_closure (Set.mem_insert _ _)
    | inv_of i =>
      rw [map_inv]
      apply (generated 5 le_rfl z t).inv_mem
      cases i
      · rw [hf];exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      · rw [hs];exact Subgroup.subset_closure (Set.mem_insert _ _)
    | mul _ _ h₁ h₂ =>
      rw [map_mul]
      exact (generated 5 le_rfl z t).mul_mem h₁ h₂
  let r := π.range.subtype.codRestrict (models (Over E)) (by
    rintro ⟨_,x,rfl⟩
    exact model_exists le_rfl z t (h' x))
  obtain ⟨p⟩ := model_charts (Over E)
  obtain ⟨m⟩ := mean_exists
  exact ⟨((Bridge.of_shear m E).trans (Bridge.of_charts p)).core r (j:=j) rfl⟩

theorem arbitrary_compression (E : Type) [Group E] [Countable E] :
    ∃ K : Type, ∃ _ : Group K, (∃ π : FTwo →* K, Function.Surjective π) ∧
    ∃ j : E →* K, Function.Injective j ∧ Diagonal.hasSection j 2 ∧
      ∃ F : Bar.CochainMap E K, (∀ n, Function.LeftInverse ((Bar.pull j).lift n) (F.lift n)) ∧
        ∀ f ∈ Exact (Bar.bd E 2), F.act 3 f ∈ Exact (Bar.bd K 2) := by
  obtain ⟨g,hg⟩ := exists_surjective_nat E
  obtain ⟨K,H,π,hπ,j,hj,⟨p⟩,_⟩ := coded g hg
  exact ⟨K,H,⟨π,hπ⟩,j,hj,p.section_three,p.extension,p.retraction,p.exactness⟩

end ZeroSeminorm.Obstruction
