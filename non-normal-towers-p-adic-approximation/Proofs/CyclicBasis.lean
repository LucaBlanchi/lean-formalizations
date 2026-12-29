module

public import Proofs.SharpLocal

/-! The cyclic depth parameter used by the sharpness examples is the
actual filtration of the additive p-adic integers. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Multiplicative Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

def reduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Multiplicative ℤ_[p] →* Multiplicative (ZMod (p^n)) :=
  AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom

def cyclicLevels (p : ℕ) [Fact p.Prime] (n : ℕ) := (reduction p n).ker

lemma level_iff (n : ℕ) (g : Multiplicative ℤ_[p]) :
    g ∈ cyclicLevels p n ↔ (p:ℤ_[p])^n ∣ g.toAdd := by
  change PadicInt.toZModPow n g.toAdd = 0 ↔ _
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

lemma level_anti : Antitone (cyclicLevels p) :=
  fun i j h _ hx => (level_iff i _).mpr ((pow_dvd_pow _ h).trans ((level_iff j _).mp hx))

lemma linear_pow (x : Multiplicative ℤ_[p]) (n : ℕ) :
    (x^n).toAdd = (n:ℤ_[p])*x.toAdd := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,zero_mul];rfl
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,←ih];rfl

theorem cyclic_model_proof (p : ℕ) [hp : Fact p.Prime] :
    Filtration p (cyclicLevels p) ∧ Descending (cyclicLevels p) ∧
    ∀ n : ℕ, Function.Surjective (reduction p n) ∧ (cyclicLevels p n).index = p^n := by
  refine ⟨⟨?_,level_anti,?_,?_,?_⟩,⟨level_anti,?_,?_⟩,?_⟩
  · ext x;rw [level_iff,pow_zero];simp
  · intro i g hg
    rw [level_iff,linear_pow,pow_succ']
    exact mul_dvd_mul_left _ ((level_iff i g).mp hg)
  · intro i j g hg
    obtain ⟨z,hz⟩ := (level_iff _ _).mp hg
    refine ⟨ofAdd ((p:ℤ_[p])^i*z),(level_iff i _).mpr ⟨z,rfl⟩,?_⟩
    apply toAdd.injective
    rw [linear_pow,Nat.cast_pow,hz,pow_add,mul_assoc]
    exact mul_left_comm _ _ _
  · intro i j g h _ _
    rw [mul_comm h g,inv_mul_cancel];exact Subgroup.one_mem _
  · intro i
    apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
    have pos : 0 < (p:ℝ)^(-(i:ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
    change {x : ℤ_[p] | ofAdd x ∈ cyclicLevels p i} ∈ 𝓝 (0:ℤ_[p])
    apply Filter.mem_of_superset (Metric.closedBall_mem_nhds (0:ℤ_[p]) pos)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact (level_iff _ _).mpr (Ideal.mem_span_singleton.mp
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hx))
  · intro g hg
    apply toAdd.injective
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change PadicInt.toZModPow n g.toAdd = PadicInt.toZModPow n 0
    rw [map_zero]; exact hg n
  · intro n
    have surj : Function.Surjective (reduction p n) := by
      intro y
      refine ⟨ofAdd (y.toAdd.val:ℤ_[p]),?_⟩
      apply toAdd.injective
      change PadicInt.toZModPow n (y.toAdd.val:ℤ_[p]) = y.toAdd
      rw [map_natCast,ZMod.natCast_zmod_val]
    refine ⟨surj,?_⟩
    rw [cyclicLevels,Subgroup.index_eq_card,Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective (reduction p n) surj).toEquiv]
    exact Nat.card_zmod _

end NonNormalTower
