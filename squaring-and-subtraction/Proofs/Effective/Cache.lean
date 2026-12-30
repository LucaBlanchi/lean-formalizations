module

public import Proofs.Effective.Usable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Precomputation at one long run. All digit evaluations share the
same pair of registers, the tower and the tower minus the cap. -/
@[expose] public noncomputable section
namespace AMC.Effective
open Simulation

def fund (m k : ℕ) := 2^(8^(m+1)*k)

def Cache (S : Set ℤ) (t m : ℕ) :=
  ∀ k ≥ 2, ∃ r T, Bag r T ∧ 0 ∈ T ∧ r ≤ 3*t+fund m k ∧ Usable S T k (fund m k)

variable {S : Set ℤ} {T : Set ℕ} {k m t b M u : ℕ} {x : ℤ}

lemma fund_step (m k : ℕ) : fund (m+1) k = fund m (4*k)^2 := by
  unfold fund
  rw [←pow_mul,pow_succ (8:ℕ) (m+1)]
  congr 1;ring

lemma fund_large (m k : ℕ) (hk : 2 ≤ k) : 8*(2^k+1) ≤ fund m k := by
  have a : 8 ≤ 8^(m+1) := Nat.le_self_pow (by omega) _
  have l : k+4 ≤ 8^(m+1)*k := (by omega : k+4 ≤ 8*k).trans (Nat.mul_le_mul_right _ a)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) l)
  have := Nat.one_le_pow k 2 (by decide)
  rw [pow_add]
  omega

lemma initial : Cache {1,2} 0 0 := by
  intro k hk
  let T := Set.Iic (2:ℕ)
  have f := fund_large 0 k hk
  have pn := Nat.one_le_pow k 2 (by decide)
  refine ⟨1,T,Bag.small 1,by exact show 0 ≤ (2:ℕ) by decide,by omega,?_⟩
  intro x hx
  have l : x.natAbs ≤ tower k*2^(2^k) :=
    hx.bound (by decide : 0 < 2) (by intro z hz;rcases hz with rfl|e;decide;change z = 2 at e;rw [e];decide)
  unfold tower at l
  rw [←pow_add] at l
  have w : x.natAbs < 2^(2^k+2^k+1) :=
    l.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have table : Table 2 1 T := twoTable (show 0 ≤ (2:ℕ) by decide) (show 1 ≤ (2:ℕ) by decide) (show 2 ≤ (2:ℕ) by decide)
  exact (Pay.binary table w).more (by omega)

lemma Cache.add (h : Cache S t m) (x' : Formula S x 2 2) : Cache (insert x S) (t+1) (m+1) := by
  intro k hk
  obtain ⟨r,T,bag,hz,l,ok⟩ := h (4*k) (by omega)
  have le : fund m (4*k) ≤ fund (m+1) k := by rw [fund_step];exact Nat.le_self_pow (by decide) _
  have deg : 2 ≤ 2^(k+2) := Nat.le_self_pow (by omega) _
  exact ⟨r,T,bag,hz,by omega,(ok.adjoin hk (x'.weaken deg le_rfl)).more le⟩

lemma prep (h : Usable S T (4*k) b) (hz : 0 ∈ T) (hk : 2 ≤ k) (hm : 2 ≤ M)
    (own : Own S (M:ℤ)) :
    Pay T (base M k) b ∧ Pay T (2*base M k) b ∧ Pay T (base M k^2-base M k) b := by
  let V := base M k
  have v := peak_power own k
  have e : 2^(k+2)+2^(k+2) ≤ 2^(4*k) := by
    rw [← two_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z := tower_big (4*k)
  have l : 1 ≤ V := Nat.one_le_pow _ _ (by omega)
  have f : V ≤ V^2 := Nat.le_self_pow (by decide) _
  have de : 2^(k+2) ≤ 2^(4*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have a := h.toNat hz (v.weaken de (by omega))
  have b' := h.toNat hz ((v.add v).weaken (max_le de de) (by omega))
  have c := h.toNat hz (((v.mul v).sub v).weaken (max_le e de) (by omega))
  change Pay T V b ∧ Pay T (2*V) b ∧ Pay T (V^2-V) b
  rw [two_mul]
  refine ⟨by simpa using a,by simpa only [V,←Nat.cast_add,Int.toNat_natCast] using b',?_⟩
  simpa only [V,←sq,←Nat.cast_pow,←Nat.cast_sub f,Int.toNat_natCast] using c

lemma Cache.run (h : Cache S t m) (hm : 2 ≤ M) (own : Own S (M:ℤ))
    (bound : ∀ z ∈ S, Int.natAbs z ≤ M) (u : ℕ) :
    Cache (insert (↑(M^(2^u):ℕ):ℤ) S) (t+u) (m+1) := by
  intro k hk
  let B := fund m (4*k)
  have fl : 8*(2^k+1) ≤ B :=
    (Nat.mul_le_mul_left 8 (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 4*k)) 1)).trans
        (fund_large m (4*k) (by omega))
  have pn := Nat.one_le_pow k 2 (by decide)
  have p : 8 ≤ B := by omega
  have fs : fund (m+1) k = B^2 := fund_step m k
  have le : 4*B+1 ≤ fund (m+1) k := by rw [fs];nlinarith [Nat.mul_le_mul_right B p]
  obtain ⟨r,T,bag,hz,l,ok⟩ := h (4*k) (by omega)
  change r ≤ 3*t+B at l
  by_cases short : u ≤ k+2
  · have z : Formula S (↑(M^(2^u):ℕ):ℤ) (2^u) 1 := by simpa using own.pow (2^u)
    refine ⟨r,T,bag,hz,by omega,(ok.adjoin hk (z.weaken
      (Nat.pow_le_pow_right (by decide) short) (by decide))).more ?_⟩
    change B ≤ _;omega
  let X := M^(2^u)
  let V := base M k
  have v : V ≤ X := Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hv,hd,hq⟩ := prep ok hz hk hm own
  obtain ⟨r₁,T₁,h₁,l₁,v₁,b₁⟩ := hv r T bag Set.Subset.rfl
  obtain ⟨r₂,T₂,h₂,l₂,d₂,b₂⟩ := hd _ _ h₁ l₁
  obtain ⟨r₃,T₃,h₃,l₃,q₃,b₃⟩ := hq _ _ h₂ (l₁.trans l₂)
  have zz := l₃ (l₂ (l₁ hz))
  obtain ⟨U,hu,hb,hg⟩ := h₃.grow zz (l₃ d₂) q₃ (u-(k+2))
  have e : (base M k)^(2^(u-(k+2))) = X := by
    rw [base,←pow_mul,←pow_add,Nat.add_sub_of_le (by omega)]
  rw [e] at hg
  have new := hb.new hg (hu (l₃ (l₂ v₁))) X (.inl (Nat.sub_add_cancel v).symm)
  have sub : T ⊆ insert X U := fun _ h => .inr (hu (l₃ (l₂ (l₁ h))))
  have pay : (2^k+1)*(B+3) ≤ fund (m+1) k := by
    rw [fs]
    nlinarith [Nat.mul_le_mul_right B fl]
  change r₁ ≤ r+B at b₁
  change r₂ ≤ r₁+B at b₂
  change r₃ ≤ r₂+B at b₃
  exact ⟨_,_,new,sub hz,by omega,((ok.extend sub).tall (sub hz) hk hm bound own v
    (.inl rfl) (.inr hg)).more pay⟩

end AMC.Effective
