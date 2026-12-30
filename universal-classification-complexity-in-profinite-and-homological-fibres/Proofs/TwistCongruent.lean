module

public import Proofs.TwistQuot
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable (ρ : Act G M) {a z : G} {m k : ℕ}

def Congruent (g : G) (m : ℕ) :=
  ∀ x : M, ∃ y : M, op ρ g x - x = m • y

lemma cong_iff : Congruent ρ a m ↔ onMod ρ m a = 1 := by
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro x; obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective x
    change modOut M m (op ρ a b) = modOut M m b
    rw [← sub_eq_zero,← map_sub]
    obtain ⟨y,hy⟩ := h b
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,hy.symm⟩
  intro h x
  have he : modOut M m (op ρ a x) = modOut M m x :=
    DFunLike.congr_fun h (modOut M m x)
  rw [← sub_eq_zero,← map_sub] at he
  obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
  exact ⟨y,hy.symm⟩

lemma cong_power (h : Congruent ρ a m) (k : ℕ) : Congruent ρ (a^k) m := by
  rw [cong_iff,map_pow,(cong_iff ρ).mp h,one_pow]

lemma cong_sq (h : Congruent ρ a m) (hm : 2 ∣ m) : Congruent ρ (a^2) (m*2) := by
  intro x; obtain ⟨y,hy⟩ := h x; obtain ⟨b,hb⟩ := h y
  obtain ⟨c,rfl⟩ := hm
  let t := 2*c
  refine ⟨y + c • b,?_⟩
  have he : op ρ a x = t • y + x := sub_eq_iff_eq_add.mp hy
  have he' : op ρ a y = t • b + y := sub_eq_iff_eq_add.mp hb
  rw [sq,op_mul,AddMonoidHom.comp_apply,he,map_add,map_nsmul,he',he]
  change t • (t • b + y) + (t • y + x) - x = (t*2) • (y + c • b)
  unfold t
  module

lemma cong_rise (h : Congruent ρ a 2) (hk : k ≠ 0) (he : z*a*z⁻¹ = a^(2^k))
    (i : ℕ) : Congruent ρ a (2^(i+1)) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have H := cong_sq ρ ih (dvd_pow_self _ (Nat.succ_ne_zero i))
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ' 2 l,pow_mul] at he
    have hc := cong_power ρ H (2^l)
    rw [← he,cong_iff] at hc
    rw [cong_iff,pow_succ]
    have e : a = z⁻¹*(z*a*z⁻¹)*z := by group
    rw [e,map_mul,map_mul,hc,mul_one,← map_mul,inv_mul_cancel,map_one]

end ProfiniteFibres.Ordinary.Twisted
