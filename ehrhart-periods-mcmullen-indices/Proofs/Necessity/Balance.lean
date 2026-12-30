module
public import Proofs.Necessity.Profile
public import Proofs.Necessity.Rank
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

theorem balance (hm : ∀ i, m ≤ i) (hh : 0 < h) (hd : h < D)
    (gm : Grid ((h:ℝ) • V m)) (he : ∀ i ≠ m, Grid ((D:ℝ) • V i))
    (dim_eq : Fintype.card ι = d+1)
    (endp : Ends (diff D d (diff h 2 (liftNat (L (convexHull ℝ (Set.range V)))))))
    (hg : Good V s) (hms : m ∈ s) (hs : s.card = d+2) :
    ∃ w ∈ Pac V m s h D h, w m = 0 := by
  let T := Cells V m
  let a := fun t : T => strip V m t.val h D d
  let f := liftNat (L (convexHull ℝ (Set.range V)))
  have eq : diff D d (diff h 1 f) = ∑ t : T,a t := by
    unfold f
    rw [partition hm (ht m h D),diff_sum,diff_sum]
    rfl
  have ok : ∀ᶠ k : ℕ in atTop, ∀ t : T, a t ((k:ℤ)*D+h) ≤ a t ((k:ℤ)*D) ∧
      (t.val.card = d+2 → a t ((k:ℤ)*D+h) = a t ((k:ℤ)*D) →
        ∃ w ∈ Pac V m t.val h D h, w m = 0) := by
    apply eventually_all.mpr
    intro t
    apply strip_cmp t.property.1 t.property.2 hh hd gm he
    simpa [dim_eq] using num t.property.1
  obtain ⟨k,le,hk⟩ := (ok.and ((along (r:=h) (hh.trans hd)).eventually endp)).exists
  have sum_eq : (∑ t : T,a t ((k:ℤ)*D+h)) = ∑ t : T,a t ((k:ℤ)*D) := by
    have e (n : ℤ) : (∑ t : T,a t n) = diff h 1 (diff D d f) n := by
      rw [← commute,eq,Finset.sum_apply]
    rw [e,e]
    rw [commute,step,add_sub_cancel_right,sub_eq_zero] at hk
    exact hk
  let u : T := ⟨s,hg,hms⟩
  apply (le u).2 hs
  exact (le u).1.eq_of_not_lt fun lt => sum_eq.not_lt
    (sum_lt_sum (fun t _ => (le t).1) ⟨u,mem_univ _,lt⟩)

end EhrhartCaps.Nec
