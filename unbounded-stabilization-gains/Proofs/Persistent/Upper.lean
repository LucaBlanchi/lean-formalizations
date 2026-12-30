module

public import Proofs.Persistent.Encode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching upper bound for Theorem 2 even without the gain condition. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset Filter
open scoped Classical

variable {B d n N j h i : ℕ} {a : Trace B} {z : Mask}

abbrev Script (d : ℕ) := ℕ × ℕ × ℕ × ℕ × Mask × Finset Mask × Select d

def scripts (d : ℕ) : Finset (Script d) :=
  range (6*d+1) ×ˢ range (d+1) ×ˢ range (6*d) ×ˢ range (cap 0 d+6*d+1) ×ˢ
  (range (6*d)).powerset ×ˢ (range (6*d)).powerset.powerset ×ˢ univ

def decode (N d : ℕ) (p : Script d × DataSlots N d) : ℝ :=
  let ⟨⟨B,j,i,w,z,T,s⟩,v⟩ := p
  let f := fixSlot s v z i (N+w-6*d)
  (∑ y ∈ T, 1/(2:ℝ)^(∑ e ∈ y, f e))*2^(N+j)/2^B

lemma represent (p : Odd n) (hn : 2^N ≤ n) (l : stableLength n ≤ N+d)
    (hi : 6*d*threshold d + 6*d < N) :
    (n:ℝ) ∈ (scripts d ×ˢ univ).image (decode N d) := by
  obtain ⟨B,b,j,t,a,e⟩ := extract hn l
  obtain ⟨z,m,lo,up,max⟩ := max_path e p b t
  obtain ⟨i,u,f⟩ := free_param b m lo hi
  obtain ⟨s,v,h⟩ := all_slots (N:=N) b m up max ((long_count e hn b).trans t) f u
  let w := dist a z+6*d-N
  refine mem_image.mpr ⟨((B,j,i,w,z,paths a B,s),v),mem_product.mpr ⟨?_,mem_univ _⟩,?_⟩
  · have inside : paths a B ⊆ (range (6*d)).powerset :=
      fun _ h => mem_powerset.mpr ((mem_paths.mp h).sub.trans (range_mono b))
    have cl : w < cap 0 d+6*d+1 := by unfold cap w;omega
    have li := (mem_long.mp f).1.trans_le b
    simpa only [scripts,mem_product,mem_range] using
      And.intro (Nat.lt_succ_of_le b) ⟨Nat.lt_succ_of_le t,li,cl,inside m,
        mem_powerset.mpr inside,mem_univ s⟩
  have eq : N+w-6*d = dist a z := by unfold w;omega
  dsimp only [decode]
  rw [eq,sum_congr rfl fun y hy => congrArg (fun r : ℕ => 1/(2:ℝ)^r) (h y hy),
    ←expansion a le_rfl,div_eq_iff (by positivity)]
  exact e

theorem upper_odd (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ n ∈ S, Odd n ∧ 2^N ≤ n ∧ stableLength n ≤ N+d) → S.card ≤ C*N^(d-1) := by
  refine ⟨(scripts d).card*2^(d-1)+1,by omega,?_⟩
  filter_upwards [eventually_gt_atTop (6*d*threshold d+6*d),eventually_gt_atTop (cap 0 d)] with N h h'
  intro S hs
  have sub : S.image (Nat.cast : ℕ → ℝ) ⊆ (scripts d ×ˢ univ).image (decode N d) := by
    intro x hx
    obtain ⟨n,m,rfl⟩ := mem_image.mp hx
    obtain ⟨p,q,l⟩ := hs _ m
    exact represent p q l h
  have t := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ Nat.cast_injective,card_product,card_univ] at t
  have e : Fintype.card (DataSlots N d) = (cap N d+1)^(d-1) := by simp [DataSlots]
  rw [e] at t
  have f : cap N d+1 ≤ 2*N := by unfold cap at *;omega
  have b := t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f _))
  rw [mul_pow,←mul_assoc] at b
  exact b.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

end ChainLengths.Gains
