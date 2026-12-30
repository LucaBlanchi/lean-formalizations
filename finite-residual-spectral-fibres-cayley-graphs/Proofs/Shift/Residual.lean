module
public import Proofs.Shift.Above

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable (f : Colour) (n : ℕ)

lemma zero_index {z : P} (hz : qmap f n z ∈ Subgroup.center (J f n)) (x : P) :
    ⁅z,x⁆ ∈ D₂ := by
  apply ((killed f n).mp ?_).1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_center_iff.mp hz _).symm

lemma centre_eq : Subgroup.center (J f n) = derivedSeries (J f n) 2 := by
  apply le_antisymm _ (central f n)
  rw [← map_derivedSeries_eq (surj f n)]
  intro z hz
  obtain ⟨x,rfl⟩ := surj f n z
  refine ⟨x,?_,rfl⟩
  have ha : line a (atom (index 1)) := by simpa [cj] using line.test 1
  have he := (ha.br x).unique (empty_line (zero_index f n hz a))
  have hi : index x = 0 := by
    by_contra hn
    exact ha.boost (by simp [atom]) hn he
  obtain ⟨c,hc⟩ := line.exists_for ((index_zero x).mp hi)
  have he' : ⁅X,x⁆ ∈ D₂ := by
    rw [← commutatorElement_inv]
    exact D₂.inv_mem (zero_index f n hz X)
  have ht := (hc.br X).unique (empty_line he')
  have : c = 0 := free_shift (sub_eq_zero.mp ht) (by simp [index])
  subst c;exact hc.zero

lemma test_survives (w : P) : qmap f n (test w) = 1 ↔ (sign f (index w) : ZMod n) = 0 := by
  rw [killed,count_test,and_iff_right (test_mem _)]

lemma kill_every {u : Bits} (hu : Rich u) (hf : Tail f u)
    {H : Type} [Group H] [Finite H] (m : J f n →* H) :
    derivedSeries (J f n) 2 ≤ m.ker := by
  let k := Nat.card H
  have hk : 0 < k := Nat.card_pos
  obtain ⟨t,ht,_⟩ := forces hu hf hk 0 ∅
  rw [add_zero] at ht
  let w := (pick t)^k
  have he : count f (test w) = 1 ∨ count f (test w) = -1 := by
    rw [count_test,show index w = k • t by rw [show w = _ from rfl,index_pow,picked]]
    exact ht
  have hm : m (qmap f n w) = 1 := by rw [show w = _ from rfl,map_pow,map_pow,pow_card_eq_one']
  have hh : m (qmap f n (test w)) = 1 := by
    simp only [test,map_commutatorElement,map_mul,map_inv,hm,one_mul,inv_one,mul_one]
    simp
  rw [← map_derivedSeries_eq (surj f n)]
  rintro _ ⟨x,hx,rfl⟩
  let d := count f x * count f (test w)
  have h : qmap f n x = qmap f n ((test w)^d) := by
    rw [self_eq _ _ hx (D₂.zpow_mem (test_mem _) _),count_pow _ (test_mem _)]
    unfold d
    rcases he with e|e <;> simp [e]
  rw [MonoidHom.mem_ker,h,map_zpow,map_zpow,hh,one_zpow]

lemma residual {u : Bits} (hu : Rich u) (hf : Tail f u) (x : J f n) :
    x ∈ derivedSeries (J f n) 2 ↔ ∀ (H : Type) [Group H] [Finite H] (m : J f n →* H), m x = 1 := by
  refine ⟨fun h _ _ _ l => kill_every f n hu hf l h,fun hh => ?_⟩
  obtain ⟨w,rfl⟩ := surj f n x
  rw [← map_derivedSeries_eq (surj f n)]
  refine ⟨w,?_,rfl⟩
  by_contra hn
  obtain ⟨H,_,_,l,he,ht⟩ := survives hn
  exact ht (hh H (QuotientGroup.lift (K f n) l (fun _ hw => he hw.1)))

end FiniteResidual.Shift
