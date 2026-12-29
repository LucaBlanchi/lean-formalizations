module
public import Proofs.Selberg
public import Proofs.Height
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
noncomputable section
namespace SimplexRemoval.Sieve
open Finset Function Filter Topology
open scoped BigOperators
variable {P A B : Finset ℕ} {R p W w : ℕ} {T : Type} [Fintype T]
open Box
variable {k N : ℕ} {L : Pattern (Fin k)}


abbrev Indices (L : Pattern (Fin k)) := Σ i : Fin k, ↥(L i)
abbrev Vars (k : ℕ) := Fin k × Bool
def row (L : Pattern (Fin k)) (i : Indices L) (v : Vars k) : ℤ :=
  if v.2 = decide (v.1 ∈ i.2.val) then (v.1.val:ℤ) - i.1.val else 0
def atV (i : Indices L) (j : Fin k) : Vars k := (j,decide (j ∈ i.2.val))

theorem row_at (i : Indices L) (j : Fin k) :
    row L i (atV i j) = (j.val:ℤ) - i.1.val := by unfold row atV; exact ite_eq_left rfl

theorem neighbor (hk : 2 ≤ k) (N : ℕ) (i : Indices L) : ∃ v, IsUnit ((row L i v):ZMod N) := by
  by_cases e : i.1.val = 0
  · exact ⟨atV i ⟨1,by omega⟩,by simp [row_at,e]⟩
  let j : Fin k := ⟨i.1.val-1,by omega⟩
  have v : (j.val:ℤ) - i.1.val = -1 := by unfold j; simp only; omega
  exact ⟨atV i j,by simp [row_at,v]⟩

theorem distinct (good : Valid L) (i j : Indices L) (ne : i ≠ j) :
    ∃ r : Fin k, r ≠ i.1 ∧ row L j (atV i r) = 0 := by
  by_cases u : j.1 = i.1
  · have g : i.2.val ≠ j.2.val := by
      rcases i with ⟨i,x⟩
      rcases j with ⟨j,y⟩
      change j = i at u
      subst j
      exact fun e => ne (by rw [show x = y from Subtype.ext e])
    obtain ⟨r,h⟩ := not_forall.mp (mt Finset.ext g)
    have d : r ≠ i.1 := by
      intro e
      exact h (iff_of_false (e ▸ good i.1 i.2.val i.2.property)
        (show r ∉ j.2.val by rw [e,← u]; exact good j.1 _ j.2.property))
    refine ⟨r,d,?_⟩
    have e : decide (r ∈ i.2.val) ≠ decide (r ∈ j.2.val) := by
      intro q; apply h
      exact ⟨fun a => of_decide_eq_true (q ▸ decide_eq_true a),fun b => of_decide_eq_true (q.symm ▸ decide_eq_true b)⟩
    exact ite_eq_right e
  exact ⟨j.1,u,by simp [row,atV]⟩

theorem free (hk : 2 ≤ k) (good : Valid L) (hw : k ≤ w) (t : p ∈ large w R) :
    FreeRows (row L) p (primorial w) := by
  have hp := largePrime w R p t
  let : Fact p.Prime := ⟨hp⟩
  have unit : IsUnit ((primorial w):ZMod p) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    intro d
    have h := Nat.mem_primeFactors.mpr ⟨hp,d,(primorial_pos w).ne'⟩
    rw [primes_primorial] at h
    exact (mem_sdiff.mp t).2 h
  constructor
  · intro i
    obtain ⟨v,u⟩ := neighbor hk p i
    exact ⟨v,unit.mul u⟩
  intro i j h
  obtain ⟨r,d,y⟩ := distinct good i j h
  refine ⟨atV i r,unit.mul ?_,y⟩
  have n := hw.trans_lt (large_lt t)
  rw [row_at,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  apply isUnit_iff_ne_zero.mpr
  rw [sub_ne_zero]
  intro eq
  have z := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (r.isLt.trans n),ZMod.val_natCast_of_lt (i.1.isLt.trans n)] at z
  exact d (Fin.ext z)

def unpack (N k : ℕ) : (Vars k → ZMod N) ≃ Pair (Fin k) (ZMod N) where
  toFun x := (fun j => x (j,false), fun j => x (j,true))
  invFun x j := if j.2 then x.2 j.1 else x.1 j.1
  left_inv x := by funext ⟨i,b⟩; cases b <;> rfl
  right_inv _ := rfl

def coeffs (N k : ℕ) (i : Fin k) : ZMod N := (i.val : ZMod N)
theorem lin_eq (x : Vars k → ZMod N) (i : Indices L) :
    lin (row L i) x = AP.form (coeffs N k) i.1 (mix (unpack N k x) i.2.val) := by
  rw [lin,Fintype.sum_prod_type,AP.form,AP.coord,AP.total,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : j ∈ i.2.val <;> simp [row,mix,unpack,coeffs,e,sub_mul]

theorem val_eq [NeZero N] (L : Pattern (Fin k)) (ν : ZMod N → ℝ) :
    val L (fun i x => ν (AP.form (coeffs N k) i x)) =
      𝔼 x : Vars k → ZMod N, ∏ i : Indices L, ν (lin (row L i) x) := by
  symm
  apply Fintype.expect_equiv (unpack N k)
  intro x
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  simp only [lin_eq,copies]
  exact prod_attach _ (fun S => ν (AP.form (coeffs N k) i (mix (unpack N k x) S)))

end SimplexRemoval.Sieve
