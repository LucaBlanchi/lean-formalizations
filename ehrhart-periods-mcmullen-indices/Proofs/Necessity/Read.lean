module
public import Proofs.Necessity.Monomial

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {D h i d : ℕ} {c : ℕ → Seq}

theorem Ends.replace {f g : Seq} (e : Ends f) (eq : f =ᶠ[atTop] g) : Ends g :=
  eq.symm.trans (show f =ᶠ[atTop] 0 from e)

theorem read (pd : ∀ i ≤ d, Per D (c i)) (hd : 0 < D) (hh : 0 < h) (le : i ≤ d)
    {k : ℕ} (hk : d < k)
    (e : Ends (diff D i (diff h k (∑ j ∈ range (d+1), term (c j) j)))) :
    Per h (c i) := by
  induction d with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [sum_range_succ,sum_range_zero,zero_add,commute] at e
    exact extract (pd _ le) hd e
  | succ d ih =>
    have leadingEq := e.next le
    rw [commute, diff_sum] at leadingEq
    have low (j : ℕ) (hj : j ∈ range d.succ) :
        diff D d.succ (term (c j) j) = 0 :=
      vanish (pd j (mem_range.mp hj).le) hd (mem_range.mp hj)
    rw [sum_range_succ, sum_eq_zero low,zero_add] at leadingEq
    have per := extract (pd _ le_rfl) hd leadingEq
    rcases le.eq_or_lt with rfl|lt
    · exact per
    rw [sum_range_succ,diff_add,vanish per hh hk,add_zero] at e
    exact ih (fun j hj => pd j (by omega)) (by omega) (by omega) e

theorem roof (pd : ∀ i ≤ d+1, Per D (c i)) (hd : h ∣ D) (hD : 0 < D) (hh : 0 < h)
    (p : Per h (c d)) (t : Per h (c (d+1))) :
    Ends (diff D d (diff h 2 (∑ j ∈ range (d+2), term (c j) j))) := by
  rw [sum_range_succ,diff_add,diff_add,commute D d h 2 (∑ j ∈ range (d+1), term (c j) j),
    diff_sum,sum_range_succ, sum_eq_zero (s := range d) (fun j hj =>
      vanish (pd j (by have := mem_range.mp hj;omega)) hD (mem_range.mp hj)),
    zero_add,leading (pd d (by omega)) hD]
  have z : Δ h (fun n => c d n * ((D:ℚ)^d * d.factorial)) = 0 := by
    ext n; simp [Δ,p.down]
  rw [show diff h 2 (fun n => c d n * ((D:ℚ)^d * d.factorial)) = _ from succ _ 1 _,z,diff_zero,zero_add]
  exact top_diff hd hh t d

def liftNat (f : ℕ → ℚ) : Seq := fun n => if n < 0 then 0 else f n.toNat

theorem expansion {p : ℕ → ℕ} {P : Set (Fin d → ℝ)} (profile : Profile p P)
    (hD : 0 < D) (per : ∀ i < d, p i ∣ D) :
    ∃ c : ℕ → Seq, (∀ i ≤ d, Per D (c i)) ∧ (∀ h, Per h (c d)) ∧
      (∀ i < d, ∀ h, Per h (c i) ↔ p i ∣ h) ∧
      liftNat (L P) =ᶠ[atTop] ∑ j ∈ range (d+1), term (c j) j := by
  obtain ⟨c,hc,ht,hp⟩ := profile
  have he (i : ℕ) (hi : i ≤ d) (n : ℕ) : c i (n+D) = c i n := by
    rcases hi.eq_or_lt with rfl|hlt
    · rw [ht,ht n]
    exact (hp _ hlt D).mpr (per _ hlt) n
  refine ⟨fun i => periodic D (c i),fun _ _ => per_periodic _ _,
    fun h => periodic_more hD (he d le_rfl) (fun n => by rw [ht,ht n]),?_,?_⟩
  · intro i hi h
    rw [← hp i hi h]
    refine ⟨fun hh n => ?_,periodic_more hD (he i hi.le)⟩
    rw [← periodic_nat (he i hi.le) (n+h), ← periodic_nat (he i hi.le) n,Nat.cast_add]
    exact hh n
  filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
  lift n to ℕ using hn
  simp only [liftNat,ite_eq_right (not_lt.mpr (Int.natCast_nonneg n)),Int.toNat_natCast,hc,sum_apply]
  apply sum_congr rfl
  intro i hi
  rw [term,periodic_nat (he i (by have := mem_range.mp hi;omega)),Int.cast_natCast]

end EhrhartCaps.Nec
