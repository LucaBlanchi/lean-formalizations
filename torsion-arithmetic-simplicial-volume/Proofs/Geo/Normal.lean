module

public import Proofs.Geo.UnitScore

/-! Normalized exterior cups and the monotonicity of ordinal maps. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def Normal (f : X _⦋m⦌ → R) :=
  ∀ (n : ℕ) (x : X _⦋n⦌) (a : ⦋m⦌ ⟶ ⦋n⦌),
    f (act x a) ≠ 0 → StrictMono (fun i : Fin (m+1) => (a i : Fin (n+1)))

lemma rigid (a : ⦋m⦌ ⟶ ⦋m⦌)
    (h : StrictMono (fun i : Fin (m+1) => (a i : Fin (m+1)))) : a = 𝟙 ⦋m⦌ := by
  have f : ∀ i : Fin (m+1), i.val ≤ (a i).val := by
    intro i
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i e => exact Nat.succ_le_of_lt (lt_of_le_of_lt e (h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)))
  have g : ∀ i : Fin (m+1), (a i).val ≤ i.val := by
    intro i
    induction i using Fin.reverseInduction with
    | last => exact Nat.le_of_lt_succ (a (Fin.last m)).isLt
    | cast i e => exact Nat.le_of_lt_succ (lt_of_lt_of_le (h (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) e)
  ext i
  exact le_antisymm (g i) (f i)

def exterior (d : ℕ) (f : X _⦋m⦌ → R) (g : Y _⦋n⦌ → R) (w : (pair X Y) _⦋d⦌) :=
  f (front m (X:=X) w.1) * g (back n (X:=Y) w.2)

lemma exterior_closed (e : m+n=d) {f : X _⦋m⦌ → R} {g : Y _⦋n⦌ → R}
    (a : Closed R f) (b : Closed R g) : Closed R (exterior d f g) := by
  let l := fun x : (pair X Y) _⦋m⦌ => f x.1
  let r := fun y : (pair X Y) _⦋n⦌ => g y.2
  have t := fun z : (pair X Y) _⦋d+1⦌ => leibniz l r z e
  intro z
  have q := t z
  have u : δ R l (front (m+1) z) = 0 := a (front _ (X:=X) z.1)
  have v : δ R r (back (n+1) z) = 0 := b (back _ (X:=Y) z.2)
  rw [u,v,zero_smul,smul_zero,smul_zero,add_zero] at q
  exact q

lemma exterior_normal (e : m+n=d) {f : X _⦋m⦌ → R} {g : Y _⦋n⦌ → R}
    (a : Normal f) (b : Normal g) : Normal (exterior d f g) := by
  intro k z t l
  have h : f (act (X:=X) z.1 (segment m d 0 ≫ t)) *
      g (act (X:=Y) z.2 (segment n d (d-n) ≫ t)) ≠ 0 := by
    erw [←act_twice (X:=X) (m:=k) (d:=d) (e:=m) z.1 t (segment m d 0),
      ←act_twice (X:=Y) (m:=k) (d:=d) (e:=n) z.2 t (segment n d (d-n))]
    exact l
  have p := a _ z.1 (segment m d 0 ≫ t) (left_ne_zero_of_mul h)
  have q := b _ z.2 (segment n d (d-n) ≫ t) (right_ne_zero_of_mul h)
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  by_cases r : i.val < m
  · let j : Fin m := ⟨i.val,r⟩
    have u := p (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
    change t (segment m d 0 j.castSucc) < t (segment m d 0 j.succ) at u
    rw [show segment m d 0 j.castSucc = i.castSucc by
      apply Fin.ext;change min (0+i.val) d = i.val;omega,
      show segment m d 0 j.succ = i.succ by
      apply Fin.ext;change min (0+(i.val+1)) d = i.val+1;omega] at u
    exact u
  let j : Fin n := ⟨i.val-m,by omega⟩
  have u := q (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  change t (segment n d (d-n) j.castSucc) < t (segment n d (d-n) j.succ) at u
  rw [show segment n d (d-n) j.castSucc = i.castSucc by
    apply Fin.ext;change min (d-n+(i.val-m)) d = i.val;omega,
    show segment n d (d-n) j.succ = i.succ by
    apply Fin.ext;change min (d-n+(i.val-m+1)) d = i.val+1;omega] at u
  exact u

end External

end CapVolume
