module

public import Proofs.SharpTorsion
public import Proofs.Ranks
public import Proofs.Incidence

/-! The two integral sharpness examples at cyclic depth n. The torus
acts trivially on the sheets. For the mapping torus the stable letter
cycles them. The groups are calculated from the integral coboundary. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Mapping Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

theorem shiftOne (A p n : ℕ) :
    (Equiv.addLeft (ht (stable A) 1 : ZMod (p^n)) : Equiv.Perm _) = 1 := by
  ext y; change _ + y = y; simp [ht]

theorem shiftMul (A p n : ℕ) (g h : Bg A) :
    (Equiv.addLeft (ht (stable A) (g*h) : ZMod (p^n)) : Equiv.Perm _) =
    (Equiv.addLeft (ht (stable A) g : ZMod (p^n)) : Equiv.Perm _) *
    Equiv.addLeft (ht (stable A) h : ZMod (p^n)) := by
    ext y
    change (↑(ht (stable A) (g*h)) : ZMod (p^n)) + y =
      ↑(ht (stable A) g) + (↑(ht (stable A) h) + y)
    rw [show ht (stable A) (g*h) = ht (stable A) g + ht (stable A) h by rw [ht,map_mul];rfl,Int.cast_add,add_assoc]

def shift (A p n : ℕ) : Motion (Bg A) (ZMod (p^n)) where
  toFun g := Equiv.addLeft (ht (stable A) g : ZMod (p^n))
  map_one' := shiftOne A p n
  map_mul' := shiftMul A p n

lemma shift_orders (A p n : ℕ) : HasPOrders p (shift A p n) := by
  intro g
  refine ⟨n,?_⟩
  rw [←map_pow]
  ext y
  change (↑(ht (stable A) _) : ZMod (p^n)) + y = y
  rw [ht_pow,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_add]

lemma shift_rank (A n : ℕ) (y : ZMod (p^n)) :
    rank p (stable A) (shift A p n) y = n := by
  have fixes (g : Bg A) :
      shift A p n g y = y ↔ (p:ℤ)^n ∣ ht (stable A) g := by
    change (↑(ht (stable A) g) : ZMod (p^n)) + y = y ↔ _
    rw [add_eq_right,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
  refine rank_eq ⟨t A ^ (p^n),?_,?_⟩ (fun g => (fixes g).mp)
  · rw [fixes,ht_pow,ht_t,Nat.cast_pow,mul_one]
  · rw [ht_pow,ht_t,Nat.cast_pow,mul_one]

lemma transitive_shift (A n : ℕ) : Subsingleton (Orbits (shift A p n)) := by
  constructor
  intro x y
  rw [←cls_out x,←cls_out y,same_iff]
  let i := (y.out-x.out).val
  refine ⟨t A ^ i,?_⟩
  change (↑(ht (stable A) _) : ZMod (p^n)) + x.out = y.out
  rw [ht_pow,ht_t,mul_one,Int.cast_natCast,show i = _ from rfl,ZMod.natCast_zmod_val,sub_add_cancel]

lemma shift_torsion (p n : ℕ) [hp : Fact p.Prime] :
    Nat.card (Away p (Cellular (shift (slope p) p n))) = sharpUnit p n := by
  let α := shift (slope p) p n
  let := Fintype.ofFinite (Orbits α)
  have ss : Subsingleton (Orbits α) := transitive_shift _ _
  let u := cls α 0
  have univ : (Finset.univ : Finset (Orbits α)) = {u} := by
    ext v; simp [Subsingleton.elim v u]
  have co : p.Coprime (slope p) := by rw [slope,firstDepth,pow_succ']; simp
  have ht : (sharpUnit p n).Coprime p := by
    rw [Nat.coprime_comm,hp.out.coprime_iff_not_dvd]
    intro hd
    exact hp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((sharp_exact p n).2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have he : modulus p α u = p^(firstDepth p+n)*sharpUnit p n := by
    rw [modulus,period,shift_rank,(sharp_exact p n).1,Nat.add_sub_cancel_left]
  let e := diagonal (shift_orders (slope p) p n) co (show 0 < slope p by unfold slope;omega)
  rw [Nat.card_congr (awayEquiv p e),away_pi,univ,Finset.prod_singleton]
  change Nat.card (Away p (ZMod (modulus p α u))) = _
  rw [he,away_cyclic ht]

def torus (p n : ℕ) : Motion (Bg 1) (ZMod (p^n)) := 1

lemma torus_count (p n : ℕ) [Fact p.Prime] :
    Module.finrank ℤ (Cellular (torus p n)) = p^n := by
  have ord : HasPOrders p (torus p n) := fun g => ⟨0,by simp [torus]⟩
  have bij : Function.Bijective (cls (torus p n)) := by
    refine ⟨fun _ _ h => ?_,fun u => ⟨u.out,cls_out u⟩⟩
    obtain ⟨_,hg⟩ := (same_iff _ _ _).mp h
    exact hg
  rw [torus_rank ord,←Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_zmod]

abbrev CellH {A : ℕ} {Y : Type} (α : Motion (Bg A) Y) :=
  (Y → ℤ) ⧸ (differential α).range

lemma cell_tor (n : ℕ) :
    Nat.card (Away p (CellH (shift (slope p) p n))) = sharpUnit p n := by
  rw [←Nat.card_congr (awayEquiv p (incidenceEquiv _)),shift_torsion]

lemma cell_rank (n : ℕ) :
    Module.finrank ℤ (CellH (torus p n)) = p^n := by
  rw [←(incidenceEquiv _).toIntLinearEquiv.finrank_eq,torus_count]

theorem tor_example (p : ℕ) [Fact p.Prime] :
    let T := fun n => Nat.card (Away p (CellH (shift (slope p) p n)))
    ∃ x : ℤ_[p], Tendsto (fun n => (T n : ℤ_[p])) atTop (𝓝 x) ∧
      ∀ d, (p:ℤ_[p])^(d+1) ∣ (T d : ℤ_[p])-x ∧ ¬(p:ℤ_[p])^(d+2) ∣ (T d : ℤ_[p])-x := by
  simpa only [cell_tor] using sharp_tor_proof p

theorem rat_example (p : ℕ) [hp : Fact p.Prime] :
    let b := fun n => Module.finrank ℤ (CellH (torus p n))
    Tendsto (fun n => (b n : ℤ_[p])) atTop (𝓝 0) ∧
      ∀ d, (p:ℤ_[p])^d ∣ (b d : ℤ_[p]) ∧ ¬(p:ℤ_[p])^(d+1) ∣ (b d : ℤ_[p]) := by
  simp only [cell_rank]
  refine ⟨?_,fun d => ⟨by rw [Nat.cast_pow],?_⟩⟩
  · refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p hε
    filter_upwards [eventually_ge_atTop m] with i hi
    apply lt_of_le_of_lt _ hm
    rw [←precision_iff,map_natCast,map_zero,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow _ hi
  rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_natCast,
    ZMod.natCast_eq_zero_iff]
  exact fun h => (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self d)).not_ge
    (Nat.le_of_dvd (pow_pos hp.out.pos _) h)

end NonNormalTower
