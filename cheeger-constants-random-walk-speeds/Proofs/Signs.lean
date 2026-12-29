module
public import Proofs.FourLoops
@[expose] public section
noncomputable section
namespace Cheeger.Four
open Finset Classical
open scoped commutatorElement
variable {G : Type} [Group G]
open FreeGroup (of lift lift_apply_of)

theorem idA : A 0 = 1 := by simpa using (xp 0).symm
theorem idW : W 0 = 1 := by simpa using (second 0).symm

theorem mem (i j : C) : ⁅A i,W j⁆ ∈ showLoops.range := by
  by_cases a : i = 0
  · simp [a,idA,commutatorElement_def]
  by_cases b : j = 0
  · simp [b,idW,commutatorElement_def]
  refine ⟨of (⟨i,a⟩,⟨j,b⟩),?_⟩
  simp only [showLoops,lift_apply_of,loop,xp,second,ZMod.natCast_zmod_val]

theorem byA (s i j : C) : A s * ⁅A i,W j⁆ * (A s)⁻¹ ∈ showLoops.range := by
  have t := showLoops.range.mul_mem (mem (s+i) j) (showLoops.range.inv_mem (mem s j))
  rwa [show A s * ⁅A i,W j⁆ * (A s)⁻¹ = ⁅A (s+i),W j⁆ * ⁅A s,W j⁆⁻¹ by
    rw [xsum,commutatorElement_def,commutatorElement_def,commutatorElement_def];group]

theorem byT (i j : C) : T * ⁅A i,W j⁆ * T⁻¹ ∈ showLoops.range := by
  have e : T * W j * T⁻¹ = A j := by rw [← switch,← mul_assoc,← mul_assoc,← sq,square,one_mul];group
  have u := map_commutatorElement (MulAut.conj T) (A i) (W j)
  simp only [MulAut.conj_apply,e] at u
  rw [u,invol,switch,← commutatorElement_inv]
  exact showLoops.range.inv_mem (mem j i)

def letter (t a : G) (i : Bool) := if i then t else a
def dir (x : G) (i : Bool) := if i then x else x⁻¹

theorem shifts (i j : Bool) (p : J) :
    let g := dir (letter T (A 1) i) j
    g * loop T (A 1) p * g⁻¹ ∈ showLoops.range := by
  have w : (A 1)⁻¹ = A (-1) := inv_eq_of_mul_eq_one_right (by rw [← xsum,add_neg_cancel,idA])
  have q : loop T (A 1) p = ⁅A p.1.val,W p.2.val⁆ := by
    rw [loop,xp,second,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have z : (∃ h, dir (letter T (A 1) i) j = A h) ∨ dir (letter T (A 1) i) j = T := by
    cases i <;> cases j
    · exact .inl ⟨-1,w⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inr invol
    · exact .inr rfl
  rcases z with ⟨h,hq⟩|hq
  · rw [hq,q];exact byA h _ _
  · rw [hq,q];exact byT _ _

def transport (i j : Bool) (p : J) : B := (shifts i j p).choose
theorem moved (i j : Bool) (p : J) :
    let g := dir (letter T (A 1) i) j
    g * loop T (A 1) p * g⁻¹ = showLoops (transport i j p) :=
  (shifts i j p).choose_spec.symm

def eval (t a : G) : B →* G := lift (loop t a)
def rule (t a : G) (v : Bool × Bool × J) :=
  let g := dir (letter t a v.1) v.2.1
  g * loop t a v.2.2 * g⁻¹ * (eval t a (transport v.1 v.2.1 v.2.2))⁻¹
def basic (t a : G) := ⁅a,left t a 2⁆

variable {H : Type} [Group H]
theorem map_rule (f : G →* H) (t a : G) (v : Bool × Bool × J) :
    f (rule t a v) = rule (f t) (f a) v := by
  have e : f.comp (eval t a) = eval (f t) (f a) := by
    ext p; simp [eval,map_loop]
  have z (x) : f (eval t a x) = eval (f t) (f a) x := DFunLike.congr_fun e x
  simp [rule,z,dir,letter,map_loop,apply_ite f]
theorem map_basic (f : G →* H) (t a : G) : f (basic t a) = basic (f t) (f a) := by
  rw [basic,map_commutatorElement,map_left,basic]

theorem model : basic T (A 1) = 1 ∧ ∀ v, rule T (A 1) v = 1 := by
  refine ⟨by simp [basic,left,square],?_⟩
  rintro ⟨i,j,p⟩
  exact mul_inv_eq_one.mpr (moved i j p)

theorem low_model : basic D.time D.light = 1 ∧ ∀ v, rule D.time D.light v = 1 := by
  have c (n : ℕ) (h : n = 2 ∨ n = 3) : Commute D.light (left D.time D.light n) := by
    have e := D.exchange 0 n (by rcases h with rfl|rfl <;> simp [D])
    simpa [Code.unitMove,left] using e
  have u (p : J) : loop D.time D.light p = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (((c 3 (.inr rfl)).pow_left _).pow_right _).eq
  have m : eval D.time D.light = 1 := by ext p; simp [eval,u]
  exact ⟨commutatorElement_eq_one_iff_mul_comm.mpr (c 2 (.inl rfl)).eq,
    fun v => by simp [rule,u,m]⟩
end Cheeger.Four
