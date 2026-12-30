module
public import Proofs.Shift.Recover

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable (f : Colour) (n : ℕ)
lemma index_zero (w : P) : index w = 0 ↔ w ∈ D₁ := by
  rw [coord_mem];simp [index,Prod.ext_iff]

lemma index_pow (x : P) (k : ℕ) : index (x^k) = k • index x := by
  induction k with
  | zero => simp [index,i,j]
  | succ k h => rw [pow_succ,idx_mul,h,add_smul,one_smul]

def coords : J f n →* Multiplicative Plane :=
  QuotientGroup.lift _ (MonoidHom.mk' (fun x => Multiplicative.ofAdd (index x))
    (fun x y => congrArg Multiplicative.ofAdd (idx_mul x y))) (by
      intro w hw
      exact congrArg Multiplicative.ofAdd ((index_zero _).mpr
        (derivedSeries_antitone P (by decide : 1 ≤ 2) hw.1)))

abbrev posn (x : J f n) := (coords f n x).toAdd
lemma pos_q (x : P) : posn f n (qmap f n x) = index x := rfl
lemma pos_mul (x y : J f n) : posn f n (x*y) = posn f n x + posn f n y := by
  unfold posn;rw [map_mul];rfl
lemma pos_inv (x : J f n) : posn f n x⁻¹ = -posn f n x := by unfold posn;rw [map_inv];rfl

lemma self_eq {x y : P} (hx : x ∈ D₂) (hy : y ∈ D₂) :
    qmap f n x = qmap f n y ↔ (count f x : ZMod n) = count f y := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,killed,count_mul _ hx (D₂.inv_mem hy),
    count_inv _ hy,Int.cast_add,Int.cast_neg,← sub_eq_add_neg,sub_eq_zero,and_iff_right (D₂.mul_mem hx (D₂.inv_mem hy))]

def layer (x : J f n) : Prop := posn f n x = 0
lemma comm_into {x y : J f n} (hx : layer f n x) (hy : layer f n y) :
    ⁅x,y⁆ ∈ derivedSeries (J f n) 2 := by
  obtain ⟨x,rfl⟩ := surj f n x
  obtain ⟨y,rfl⟩ := surj f n y
  rw [← map_derivedSeries_eq (surj f n)]
  exact ⟨⁅x,y⁆,bracket ((index_zero _).mp hx) ((index_zero _).mp hy),map_commutatorElement ..⟩

lemma layer_comm (x y : J f n) : layer f n ⁅x,y⁆ := by
  unfold layer;rw [commutatorElement_def,pos_mul,pos_mul,pos_mul,pos_inv,pos_inv]; abel

lemma free_shift {v : Plane} {c : Record} (h : shift v c = c) (hn : v ≠ 0) : c = 0 := by
  by_contra he
  suffices hh : ∀ F : Plane → ℤ, (∀ a, F (a-v) < F a) → False by
    rcases v with ⟨u,w⟩
    change (u,w) ≠ (0,0) at hn
    simp at hn
    rcases lt_trichotomy u 0 with l|l|l
    · exact hh (fun a => -a.1) (fun a => by simp; omega)
    · rcases lt_or_gt_of_ne (hn l) with i|i
      · exact hh (fun a => -a.2) (fun a => by simp;omega)
      exact hh Prod.snd (fun a => by simp [i])
    exact hh Prod.fst (fun a => by simp [l])
  intro F hF
  obtain ⟨a,ha,hm⟩ := exists_min_image c.support F (Finsupp.support_nonempty_iff.mpr he)
  have heq : c (a-v) = c a := by rw [← at_shift,h]
  exact (hF a).not_ge (hm _ (Finsupp.mem_support_iff.mpr (heq ▸ Finsupp.mem_support_iff.mp ha)))

lemma line.br {x : P} {c : Record} (h : line x c) (z : P) :
    line ⁅z,x⁆ (shift (index z) c - c) := by
  rw [sub_eq_add_neg]; exact (h.conj z).mul h.inv

lemma line.boost {x : P} {c : Record} (_h : line x c) (hc : c ≠ 0)
    {z : P} (hz : index z ≠ 0) : shift (index z) c - c ≠ 0 :=
  fun e => hc (free_shift (sub_eq_zero.mp e) hz)

end FiniteResidual.Shift
