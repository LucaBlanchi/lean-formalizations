module

public import Proofs.Geo.ReadWord
public import Proofs.Geo.Summands

/-! Counting weighted coordinates at a finite precision. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {S : Finset ℕ} {N : ℕ → ℕ}

def labels (p k : ℕ) [Fact p.Prime] (n : ℕ) (x : Mod p k) : Fin (p^n) :=
  ⟨x.val % p^n,Nat.mod_lt _ (NeZero.pos _)⟩

lemma labels_preserve {n : ℕ} (a : Mod p k) (t : a * p^n = 0) (x : Mod p k) :
    a * (labels p k n x).val = a * x := by
  have g : a * ((x.val % p^n : ℕ) : Mod p k) = a * (x.val : Mod p k) := by
    conv => rhs;rw [←Nat.mod_add_div x.val (p^n)]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,mul_add,←mul_assoc,t,zero_mul,add_zero]
  rwa [ZMod.natCast_zmod_val] at g

lemma count (c : Chains (Mod p k) X m) (hc : RelativeCycle A c)
    (v : ∀ i : S, i.val ≤ m) (w : ∀ i j : S, i.val%2 = j.val%2)
    (f : ∀ i : S, Fin (p^(N i)) → cocycles (Mod p k) X i)
    (e : ∀ i : S, Function.Injective (fun x => cap A c i (f i x)))
    (n : c.support → ℕ) (t : ∀ j : c.support, c j * (p:Mod p k)^(n j) = 0) :
    ∑ i : S, N i ≤ ∑ j : c.support, n j := by
  let g (x : ∀ i : S, Fin (p^(N i))) (j : c.support) :=
    ∑ i : S, (f i (x i)).val (front i.val j.val)
  let r (x : ∀ i : S, Fin (p^(N i))) (j : c.support) := labels p k (n j) (g x j)
  have z : Function.Injective r := by
    intro x y b
    apply words_injective (N:=fun i => p^(N i)) v w hc f e
    ext j
    have d := congrFun b j
    have l := congrArg (fun u : Fin (p^(n j)) => c j * (u.val : Mod p k)) d
    change c j * (labels _ _ _ (g x j)).val = c j * (labels _ _ _ (g y j)).val at l
    rw [labels_preserve _ (t j),labels_preserve _ (t j)] at l
    simpa [allWords,Finset.sum_apply,word,g,mul_sum] using l
  have b := Fintype.card_le_of_injective r z
  simp only [Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum] at b
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp b

def Detects (A : X.Subcomplex) (z : Chains R X m) :=
  ∀ d ≤ m, ∀ a : cocycles R X d, cap A z d a = 0 → a.val ∈ exacts R X d

lemma count_scaled (z c : Chains (Mod p k) X m) (hc : RelativeCycle A c)
    (hv : Detects A z) (u : c - (p:Mod p k)^h • z ∈ relations (Mod p k) A m)
    (v : ∀ i : S, i.val ≤ m) (w : ∀ i j : S, i.val%2 = j.val%2)
    (s : ∀ i : S, Separated p h k X i (Fin (p^(N i))))
    (n : c.support → ℕ) (t : ∀ j : c.support, c j * (p:Mod p k)^(n j) = 0) :
    ∑ i : S, N i ≤ ∑ j : c.support, n j := by
  unfold Separated at s
  choose f e using s
  refine count c hc v w f ?_ n t
  intro i x y a
  apply e i
  apply hv i (v i) ((p:Mod p k)^h • (f i x - f i y))
  rw [←cap_scale,←cap_congr A c _ ((Submodule.Quotient.eq _).mpr u) _ (v i),map_sub]
  exact sub_eq_zero.mpr a

end Profile

end CapVolume
