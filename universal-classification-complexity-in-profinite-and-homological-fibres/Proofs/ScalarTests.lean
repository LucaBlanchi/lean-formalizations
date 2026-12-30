module

public import Proofs.OrdinaryComparison
public import Proofs.LatticePower
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [Group G] [Group D] [AddCommGroup M]
  {p : G →* D} {F H : Mix D G M} {n : ℕ}

open ProfiniteFibres.Dilation
variable {A : Type} [CommGroup A] [IsMulTorsionFree A]
  {j : RankFour →* A} (h : Localized j)
  (e : p.ker →* A) (he : Function.Injective e)
  (hp : Function.Surjective p) (z : G) (hz : ∀ a, Commute (p z) a)

def Twice (p : G →* D) (z : G) (m : ℕ) := ∀ a : p.ker, z * a.val = (a^m).val*z

include h he hp hz
theorem rational [Module ℚ M] [Module.Injective ℤ M] {m : ℕ} (hm : 1 < m)
    (ht : Twice p z m) : OrdinaryComparison p M := by
  let : CommGroup p.ker := { (inferInstance : Group p.ker) with
    mul_comm := fun a b => he (by rw [map_mul,map_mul,mul_comm]) }
  have hw : Power p.ker M 4 := lattice_power h e he
  refine Scaler.iso ⟨⟨hp,z,hz,m,ht,fun n f hf => (hw n f hf).1 m⟩,?_⟩
  intro n
  have hn := one_lt_pow₀ hm (Nat.succ_ne_zero n)
  right; refine ⟨hn.le,?_⟩
  let k := m^(n+1)-1
  have hk : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.ne_of_gt (Nat.sub_pos_of_lt hn))
  let u := AddMonoidHom.mk' (fun a : M => (k:ℚ)⁻¹ • a) (fun _ _ => smul_add _ _ _)
  apply inv_coeff u
  intro a
  change k • ((k:ℚ)⁻¹ • a) = _
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,mul_inv_cancel₀ hk,one_smul]

theorem localized [Module.Injective ℤ M] (ht : Twice p z 2)
    (hr : Function.Surjective (fun a : p.ker => a^q)) : OrdinaryComparison p M := by
  let : CommGroup p.ker := { (inferInstance : Group p.ker) with
    mul_comm := fun a b => he (by rw [map_mul,map_mul,mul_comm]) }
  have hw : Power p.ker M 4 := lattice_power h e he
  refine Scaler.iso ⟨⟨hp,z,hz,2,ht,fun n f hf => (hw n f hf).1 2⟩,?_⟩
  intro n
  by_cases hn : 4 < n+1
  · exact Or.inl (fun f hf => (hw _ _ hf).2 hn)
  have hn' : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  have hd : 2^(n+1)-1 ∣ q := by rcases hn' with rfl|rfl|rfl|rfl <;> decide
  right; refine ⟨Nat.one_le_pow (n+1) 2 (by decide),?_⟩
  let m := 2^(n+1)-1
  have hm : m ≠ 0 := by exact ne_zero_of_dvd_ne_zero q_ne hd
  have hb : Function.Bijective (powMonoidHom (α:=p.ker) m) := by
    constructor
    · intro a b hab
      apply he; apply pow_left_injective hm
      change e a ^ m = e b ^ m
      rw [← map_pow,← map_pow]; exact congrArg e hab
    obtain ⟨k,hk⟩ := hd
    intro a; obtain ⟨b,hb⟩ := hr a
    refine ⟨b^k,?_⟩
    change (b^k)^m = a
    rw [← pow_mul,Nat.mul_comm,show m*k = q from hk.symm]; exact hb
  let r := MulEquiv.ofBijective _ hb
  exact inv_group hw r.symm.toMonoidHom (fun a => r.apply_symm_apply a)

end ProfiniteFibres.Ordinary
