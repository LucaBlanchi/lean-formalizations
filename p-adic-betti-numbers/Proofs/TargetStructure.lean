module

public import Proofs.Target
public import Mathlib.GroupTheory.Index

@[expose] public noncomputable section

namespace PadicBetti.Affine.Target

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime]

def levels (p : ℕ) [Fact p.Prime] (M : ℕ) := (red (p := p) M).ker

theorem level_index (M : ℕ) : (levels p M).index = p^(2*M) := by
  change (Subgroup.comap (red M) (⊥ : Subgroup (G p M))).index = _
  rw [Subgroup.index_comap_of_surjective _ (red_surjective M),Subgroup.index_bot,
    Nat.card_eq_fintype_card,card_G,two_mul,pow_add]

theorem level_open (M : ℕ) : IsOpen (levels p M : Set (Target p)) := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(p:ℝ)^(-(M : ℤ)),by have := hp.out.pos; positivity,?_⟩
  intro y hy
  exact MonoidHom.mem_ker.mpr (((congr_iff M _ _).mpr (Metric.mem_ball.mp hy).le).trans
    (MonoidHom.mem_ker.mp hx))

theorem level_anti : Antitone (levels p) := by
  intro m n e x hx
  have E : red n x = red n (1 : Target p) := (MonoidHom.mem_ker.mp hx).trans (map_one _).symm
  have H := G.mk.inj E
  have T {x y : ℤ_[p]} (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
      PadicInt.toZModPow m x = PadicInt.toZModPow m y := by
    rw [← PadicInt.cast_toZModPow m n e,h, PadicInt.cast_toZModPow m n e]
  have F : red m x = red m (1 : Target p) := G.ext (T H.1) (T H.2)
  exact MonoidHom.mem_ker.mpr (F.trans (map_one _))

theorem level_inf : ⨅ m, levels p m = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have E (m : ℕ) : red m x = red m (1 : Target p) :=
    (MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hx m)).trans (map_one _).symm
  exact Target.ext (PadicInt.ext_of_toZModPow.mp (fun m => (G.mk.inj (E m)).1))
    (PadicInt.ext_of_toZModPow.mp (fun m => (G.mk.inj (E m)).2))

theorem mod_cancel {k : ℕ} (hk : k ≠ 0) (m i j : ℕ)
    (e : i*k ≡ j*k [MOD p^(m+multiplicity p k)]) : i ≡ j [MOD p^m] := by
  wlog h : i ≤ j generalizing i j
  · exact (this j i e.symm (le_of_not_ge h)).symm
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ h),← Nat.sub_mul,
      pow_dvd_iff_le_emultiplicity,emultiplicity_mul hp.out.prime,
      (Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.pos_of_ne_zero hk⟩).emultiplicity_eq_multiplicity,
      Nat.cast_add] at e
  rw [Nat.modEq_iff_dvd' h,pow_dvd_iff_le_emultiplicity]
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp e

theorem finite_x (g : G p M) (i : ℕ) (e : g.x = orbit p M i) (k : ℕ) :
    (g^k).x = orbit p M (i*k) := by
  induction k with
  | zero => simp [idG,orbit]
  | succ k ih =>
    rw [pow_succ,Affine.mulx,ih,e,Nat.mul_succ,orbit_add,scale,shape]

def step (p : ℕ) [Fact p.Prime] : Target p := ⟨1,0⟩

theorem orbit_red (M i : ℕ) : PadicInt.toZModPow M (step p ^ i).x = orbit p M i := by
  change (red M (step p ^ i)).x = _
  have E : red M (step p) = h p M := by simp [step,red,h]
  rw [map_pow,E,h_pow]

theorem cancel_x {k : ℕ} (hk : k ≠ 0) {g r : Target p} (e : (g^k).x = (r^k).x) :
    g.x = r.x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  let M := m + multiplicity p k
  obtain ⟨i,hi⟩ := orbit_bijective.surjective (red M g).x
  obtain ⟨j,hj⟩ := orbit_bijective.surjective (red M r).x
  have E : (red M (g^k)).x = (red M (r^k)).x := congrArg (PadicInt.toZModPow M) e
  rw [map_pow,map_pow,finite_x _ i.val hi.symm,finite_x _ j.val hj.symm] at E
  have H := mod_cancel hk m i.val j.val ((orbit_eq _ _).mp E)
  have f (x : Target p) (a : ℕ) (e : orbit p M a = (red M x).x) :
      PadicInt.toZModPow m x.x = orbit p m a := by
    have H' : PadicInt.toZModPow M x.x = PadicInt.toZModPow M (step p ^ a).x :=
      e.symm.trans (orbit_red _ _).symm
    rw [← PadicInt.cast_toZModPow m M (by dsimp [M]; omega),H',
      PadicInt.cast_toZModPow _ _ (by dsimp [M]; omega),orbit_red]
  rw [f _ _ hi,f _ _ hj]
  exact (orbit_eq _ _).mpr H

def multiplier (x : ℤ_[p]) (k : ℕ) := ∑ i ∈ range k, factor x ^ i

theorem power (g : Target p) (k : ℕ) : g^k =
    ⟨multiplier g.x k * g.x,multiplier g.x k * g.y⟩ := by
  induction k with
  | zero => simp [multiplier,oneT]
  | succ k ih =>
    rw [pow_succ',ih]
    simp only [multiplier,sum_range_succ',pow_succ',← Finset.mul_sum]
    ext <;> simp only [mulx,muly,pow_zero] <;> ring

theorem multiplier_ne (x : ℤ_[p]) {k : ℕ} (hk : k ≠ 0) : multiplier x k ≠ 0 := by
  intro e
  have hy : (Target.mk x 0 ^ k).x = ((1 : Target p)^k).x := by
    rw [power,one_pow,oneT]; simp [e]
  have ex : x=0 := cancel_x hk hy
  simp [multiplier,ex,factor,hk] at e

instance : IsMulTorsionFree (Target p) where
  pow_left_injective k hk := by
    intro g r e
    have h : g.x = r.x := cancel_x hk (congrArg Target.x e)
    have H : (g^k).y = (r^k).y := congrArg Target.y e
    rw [power,power] at H
    exact Target.ext h (mul_left_cancel₀ (multiplier_ne r.x hk) (by simpa [h] using H))

theorem no_abelian (U : Subgroup (Target p)) (hu : U.index ≠ 0) :
    ∃ a ∈ U, ∃ b ∈ U, a*b ≠ b*a := by
  obtain ⟨k,hk,_,ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hu (step p)
  obtain ⟨l,hl,_,hb⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hu (Target.mk 0 1)
  refine ⟨_,ha,_,hb,?_⟩
  intro e
  have E := congrArg Target.y e
  rw [power,power,muly,muly] at E
  simp only [step,mul_zero,mul_one,zero_add,add_zero] at E
  have h := mul_right_cancel₀ (multiplier_ne (0:ℤ_[p]) hl.ne')
    (E.trans (one_mul _).symm)
  simp [factor,multiplier_ne _ hk.ne',show p≠0 from hp.out.ne_zero] at h

end PadicBetti.Affine.Target
