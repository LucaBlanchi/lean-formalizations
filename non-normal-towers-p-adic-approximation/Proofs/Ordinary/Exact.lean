module
public import Proofs.Ordinary.Integrate

@[expose] public noncomputable section
namespace NonNormalTower.Ordinary
open Function Finset Filter
open scoped Classical

open Monoid Mapping
variable {p : ℕ} {R : Type} [CommRing R]

lemma closed_grad (u : GroupAt p → R) : bd (grad u) = 0 := by
  funext i z
  rw [formula]
  simp only [grad,Pi.zero_apply,← mul_assoc,← pow_succ']
  rw [sum_range_sub (fun n => u (circle p i ^ n*z))]
  simp
  rw [relation,mul_inv_cancel_right,sub_self]

def walk (u : ℤ → R) : ℤ → R
  | .ofNat n => ∑ i ∈ range n, u i
  | .negSucc n => -∑ i ∈ range (n+1), u (Int.negSucc i)

lemma walk_step (u : ℤ → R) (n : ℤ) : walk u (n+1) - walk u n = u n := by
  cases n with
  | ofNat n =>
    change walk u (.ofNat (n+1)) - _ = _
    rw [walk,walk,sum_range_succ,add_sub_cancel_left];rfl
  | negSucc n =>
    cases n with
    | zero => change walk u (.ofNat 0) - _ = _;simp [walk]
    | succ n =>
      change walk u (.negSucc n) - walk u (.negSucc (n+1)) = _
      rw [walk,walk,sum_range_succ _ (n+1)]
      ring

lemma difference {B : Type} [Group B] (a : B) (ha : ∀ z : ℤ, a^z = 1 → z=0) (v : B → R) :
    ∃ u : B → R, ∀ b, u (a*b) - u b = v b := by
  let S (b : B) := Set.range fun z : ℤ => a^z*b
  have inv (b : B) : S (a*b) = S b := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+1,by simp [zpow_add,mul_assoc]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i-1,by simp [zpow_sub, mul_assoc]⟩
  let rep (b : B) := Classical.choose (show (S b).Nonempty from ⟨_,0,rfl⟩)
  have he (b : B) : rep (a*b) = rep b := by unfold rep; congr 1; exact inv b
  have dec (b : B) : ∃ n : ℤ, a^n * rep b = b := by
    have e : rep b ∈ S b := Classical.choose_spec (show (S b).Nonempty from ⟨_,0,rfl⟩)
    obtain ⟨i,hi⟩ := e
    exact ⟨-i,by rw [← hi,zpow_neg,inv_mul_cancel_left]⟩
  choose n hn using dec
  have shift (b : B) : n (a*b) = n b + 1 := by
    apply sub_eq_zero.mp
    apply ha
    rw [zpow_sub,mul_inv_eq_one]
    apply mul_right_cancel (b:=rep b)
    rw [← he b,hn,he,add_comm (n b),zpow_add,zpow_one,mul_assoc,hn]
  refine ⟨fun b => walk (fun i => v (a^i*rep b)) (n b),fun b => ?_⟩
  dsimp only
  rw [shift,he,walk_step]
  simp only [hn]

lemma onto_bd [Fact p.Prime] (f : Faces p R) : ∃ c, bd c = f := by
  have ex (i : Roles p) : ∃ u : GroupAt p → R, ∀ b,
      u (circle p i*b) - u b = f i (stem p i*b) :=
    difference _ (infinite_circle p i) _
  choose u hu using ex
  refine ⟨fun i => (0,u i),?_⟩
  funext i z
  rw [formula]
  simp only [Pi.zero_apply,zero_add,sum_const_zero,sub_zero,hu,mul_inv_cancel_left]

end NonNormalTower.Ordinary
