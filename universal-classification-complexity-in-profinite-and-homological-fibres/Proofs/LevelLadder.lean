module

public import Proofs.LevelRoot
public import Proofs.ProLift
public import Proofs.LatticePower

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B : Type} [CommGroup A] [Group B] {α : B →* MulAut A}
  {j : RankFour →* A} {m n : ℕ}

variable {D E G M : Type} [Group D] [Group E] [Group G] [AddCommGroup M]
  {N k : ℕ} {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}

variable [IsMulTorsionFree A] (h : Localized j)
  {w : B} (hw : ∀ b, Commute w b) (ha : ∀ a, α w a = a^2)

def Wide (U : Subgroup (Ext α)) (N : ℕ) :=
  fibreMod α N ≤ U ∧ ∀ b, (inr b : Ext α)^N ∈ U

variable (hU : Wide U N)

include h hw ha hU

lemma level_rung [Module.Injective ℤ M] (hN : N ∣ m) (hr : Round A N m n)
    (hp : Level U p m) (hs : Level U s n) (hu : Refines p s u) : Rung p s u M := by
  obtain ⟨_,k,hk,hNk,hk',hd⟩ := hr
  have he : (inr w : Ext α)^k ∈ U := by
    obtain ⟨a,rfl⟩ := hNk; rw [pow_mul]; exact U.pow_mem (hU.2 _) _
  obtain ⟨z,hz,hz'⟩ := hp.scalar hw ha he hk'
  let : CommGroup p.ker := { (inferInstance : Group p.ker) with
    mul_comm := fun a b => hp.inj (by rw [map_mul,map_mul,mul_comm]) }
  have hb : Power p.ker M 4 := lattice_power h _ hp.inj
  let t : Scaling p M := ⟨hp.1,z,hz,2^k,hz',fun i f hf => (hb _ f hf).1 _⟩
  apply criterion hu t (one_lt_pow₀ (show 1 < (2:ℕ) by decide) hk) hb
  intro i hi
  exact hp.rooting hs hu ((fibreMod_le hN).trans hU.1)
    (Nat.ne_of_gt (Nat.sub_pos_of_lt (one_lt_pow₀
      (one_lt_pow₀ (show 1 < (2:ℕ) by decide) hk) (Nat.succ_ne_zero i)))) (hd i hi)

lemma level_ladder [Module.Injective ℤ M] (hN : N ∣ m) (hr : Series A N k m n)
    (hp : Level U p m) (hs : Level U s n) (hu : Refines p s u) : Ladder M k p s u := by
  induction k generalizing m D with
  | zero => exact hu
  | succ k ih =>
    obtain ⟨a,hr,hk⟩ := hr
    have hc := canonical U a
    obtain ⟨v,hv⟩ := hp.factor hc hr.1
    obtain ⟨t,ht⟩ := hc.factor hs hk.dvd
    exact ⟨_,_,_,v,t,hu.unique (hv.comp ht),level_rung h hw ha hU hN hr hp hc hv,
      ih (hN.trans hr.1) hk hc ht⟩

lemma level_cone (hN : N ∣ m) {a : ℕ} (hr : Series A N 5 m a) (hr' : Series A N 5 a n)
    (hp : Level U p m) (hs : Level U s n) (hu : Refines p s u) : ConeStep p s u M := by
  have hc := canonical U a
  obtain ⟨v,hv⟩ := hp.factor hc hr.dvd
  obtain ⟨t,ht⟩ := hc.factor hs hr'.dvd
  rw [hu.unique (hv.comp ht)]
  exact later_coefficients (fun _ _ _ => level_ladder h hw ha hU hN hr hp hc hv)
    (fun _ _ _ => level_ladder h hw ha hU (hN.trans hr.dvd) hr' hc hs ht) M

end ProfiniteFibres.Ordinary
