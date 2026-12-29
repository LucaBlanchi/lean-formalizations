module
public import Proofs.Normals

@[expose] public section
noncomputable section
namespace WordTests
open Function Finset
variable {G H : Type} [Group G] [Group H] {r : ℕ}

def embed (r : ℕ) (N : Normal G) := lift r N.val.subtype

def lower (r : ℕ) (N : Normal G) := lift r (down N)

theorem lower_one (N : Normal G) (x : Fin r → G) :
    lower r N x = 1 ↔ ∃ z, x = embed r N z := by
  constructor
  · intro h
    exact ⟨fun i => ⟨x i,(down_one N _).mp (congrFun h i)⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact funext fun i => (down_one N _).mpr (z i).property

theorem lower_eq (N : Normal G) (x y : Fin r → G) :
    lower r N x = lower r N y ↔ ∃ z, y = x * embed r N z := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,lower_one]
  exact exists_congr fun z => inv_mul_eq_iff_eq_mul

theorem same_kernel (p : G →* H) (q : G →* H) (h : p.ker = q.ker) (x : Fin r → G) :
    lift r p x = 1 ↔ lift r q x = 1 :=
  ⟨lift_ker h.le,lift_ker h.ge⟩

theorem delta_pre (p : G →* H) (N : Normal H) (x : Fin r → G) :
    δ (lower r N (lift r p x)) = δ (lower r (pre p N) x) := by
  have he : lower r N (lift r p x) = 1 ↔ lower r (pre p N) x = 1 := by
    constructor
    · intro h; exact funext fun i =>
        (down_one (pre p N) _).mpr ((down_one N _).mp (congrFun h i))
    · intro h; exact funext fun i =>
        (down_one N _).mpr ((down_one (pre p N) _).mp (congrFun h i))
  unfold δ; split_ifs <;> first | rfl | tauto

def factor_equiv (p : G →* H) (hp : Surjective p) (N : Normal H) :
    Factor (pre p N) ≃* Factor N :=
  (QuotientGroup.quotientMulEquivOfEq (show (pre p N).val = ((down N).comp p).ker by
    ext x; exact (down_one N (p x)).symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((down_onto N).comp hp))

variable [Finite G] [Finite H]

def mass (N : Normal G) (x : Fin r → G) := power r (Factor N) * δ (lower r N x)

theorem avg_coset (N : Normal G) (x : Fin r → G) :
    avg (fun z => δ (x * embed r N z)) = δ (lower r N x) / power r N.val := by
  classical
  by_cases h : lower r N x = 1
  · rw [h,δ_one]
    obtain ⟨y,rfl⟩ := (lower_one _ _).mp h
    simp only [← map_mul,embed,δ_map (lift_inj (show Injective N.val.subtype from
      Subtype.val_injective) r),left,avg_δ,card_power]
  · have hh (z) : x * embed r N z ≠ 1 := by
      intro e
      exact h ((lower_one _ _).mpr ⟨z⁻¹,(eq_inv_of_mul_eq_one_left e).trans (map_inv _ _).symm⟩)
    simp [δ,h,hh]

omit [Finite G] [Finite H] in
theorem mass_pre (p : G →* H) (hp : Surjective p) (N : Normal H) (x : Fin r → G) :
    mass N (lift r p x) = mass (pre p N) x := by
  simp only [mass,power,delta_pre,Nat.card_congr (factor_equiv p hp N).toEquiv]

theorem coset_mass (N : Normal G) (x : Fin r → G) :
    power r G * avg (fun z => δ (x * embed r N z)) = mass N x := by
  rw [avg_coset]
  have e : power r G = power r (Factor N) * power r N.val := by
    unfold power; rw [N.val.card_eq_card_quotient_mul_card_subgroup,Nat.cast_mul,mul_pow]
  rw [e,mul_assoc,mul_div_cancel₀ _ (power_pos _ _).ne']
  rfl

theorem shift_mass (N M : Normal G) (x : Fin r → G) :
    avg (fun z => mass N (x * embed r M z)) = mass (M ⊔ N) x := by
  let T := post (down N) (down_onto N) M
  have e : pre (down N) T = M ⊔ N := by
    apply Subtype.ext
    unfold T
    rw [pre_post,down_ker]; rfl
  rw [← e,← mass_pre _ (down_onto N),← coset_mass]
  let g := fun y => δ (lower r N x * embed r T y)
  change _ = power r (Factor N) * avg g
  rw [← uniform (lift r (restrict (down N) (down_onto N) M))
    (lift_onto (restrict_onto _ _ _) r) g]
  simp only [mass,← mul_avg,map_mul]
  rfl

end WordTests
