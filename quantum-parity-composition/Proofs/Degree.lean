module

public import Proofs.Frontier

/-! The auxiliary register is weighted by the square root of the total
variation of the dual witness. No division at zero weights is needed. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W B : Type} [Fintype W] {n t : ℕ}

theorem low_mono (h : n ≤ t) : low B n ≤ low B t := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i,hi,a,rfl⟩
  exact ⟨i,hi.trans_le h,a,rfl⟩

theorem low_zero : low B 0 = ⊥ := by simp [low]

theorem low_constant (c : ℝ) : (fun _ => c) ∈ low B 1 := by
  have h : (fun _ => 1) ∈ low B 1 := Submodule.subset_span
    ⟨0,by decide,Fin.elim0,by ext;simp [character]⟩
  simpa [Pi.smul_def] using (low B 1).smul_mem c h

theorem low_more {u : Vec (Cube B)} (hu : u ∈ low B n) (i : B) :
    (fun y => sign (y i)*u y) ∈ low B (n+1) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,ht,a,rfl⟩ := hu
    exact Submodule.subset_span ⟨t+1,by omega,Fin.cons i a,by ext;simp [character,Fin.prod_univ_succ]⟩
  | zero => simp;exact (low B _).zero_mem
  | add x y _ _ hx hy =>
    simpa [Pi.add_def,mul_add] using (low B _).add_mem hx hy
  | smul a x _ hx =>
    simpa [Pi.smul_def,mul_left_comm] using (low B _).smul_mem a hx

def weight (h : Vec (Cube B)) : Op (Cube B) where
  toFun := fun u y => h y*u y
  map_add' := by intro u v;ext;simp [mul_add]
  map_smul' := by intro c v;ext;simp [mul_left_comm]

def weighted (h : Vec (Cube B)) (t : ℕ) := (low B t).map (weight h)

def polys (h : Vec (Cube B)) (W : Type) (n : ℕ) : Submodule ℝ (Vec (Cube B × W)) where
  carrier := {u | ∀ w, (fun y => u (y,w)) ∈ weighted h n}
  add_mem' := fun hx hy w => (weighted h n).add_mem (hx w) (hy w)
  zero_mem' := fun _ => (weighted h n).zero_mem
  smul_mem' := fun c _ hx w => (weighted h n).smul_mem c (hx w)

variable (h : Vec (Cube B))

def flag (W : Type) : Flag (Cube B × W) where
  level := polys h W
  mono _ _ hle _ hu w := Submodule.map_mono (low_mono hle) (hu w)
  zero := by
    refine le_bot_iff.mp ?_
    intro u hu
    rw [Submodule.mem_bot]
    ext i
    have e := hu i.2
    rw [weighted,low_zero,Submodule.map_bot,Submodule.mem_bot] at e
    exact congrFun e i.1

def insert (h : Vec (Cube B)) (v : Vec W) (p : Cube B × W) := h p.1*v p.2

omit [Fintype W] in
theorem inserted (v : Vec W) : insert h v ∈ (flag h W).level 1 := by
  intro i
  exact ⟨_,low_constant (v i),rfl⟩

omit [Fintype W] in
theorem raised {v : Vec (Cube B × W)} (hv : v ∈ (flag h W).level n) (i : B) :
    (fun p => sign (p.1 i)*v p) ∈ (flag h W).level (n+1) := by
  intro w
  obtain ⟨a,ha,he⟩ := hv w
  refine ⟨_,low_more ha i,?_⟩
  ext y
  change h y * (sign (y i)*a y) = sign (y i)*v (y,w)
  rw [mul_left_comm]
  exact congrArg (sign (y i)*·) (congrFun he y)

def fiber (v : Vec (Cube B × W)) (y : Cube B) (i : W) := v (y,i)

def liftOp (B : Type) (U : Op W) : Op (Cube B × W) where
  toFun := fun u p => U (fiber u p.1) p.2
  map_add' := by
    intro u v;ext p
    change U (fiber u p.1 + fiber v p.1) _ = _
    rw [map_add];rfl
  map_smul' := by
    intro c u;ext p
    change U (c • fiber u p.1) _ = _
    rw [map_smul];rfl

theorem fiber_inner [Fintype B] (u v : Vec (Cube B × W)) :
    inner u v = ∑ y, inner (fiber u y) (fiber v y) := Fintype.sum_prod_type _

theorem lifted (U : Op W) {v : Vec (Cube B × W)} (hv : v ∈ (flag h W).level n) :
    liftOp B U v ∈ (flag h W).level n := by
  intro i
  have he (w : Vec W) : U w i = ∑ j, U (basis j) i * w j := by
    have e : w = ∑ j, w j • basis j := by ext;simp [Finset.sum_apply,basis]
    conv => lhs;rw [e,map_sum]
    simp [Finset.sum_apply,mul_comm]
  have e : (fun y => (liftOp B U v) (y,i)) = ∑ j, U (basis j) i • (fun y => v (y,j)) := by
    ext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; exact he (fiber v y)
  rw [e]
  exact (weighted h n).sum_mem fun j _ => (weighted h n).smul_mem _ (hv j)

def liftGate (B : Type) [Fintype B] (U : Gate W) : Gate (Cube B × W) where
  act := liftOp B U.act
  preserve u v := by
    rw [fiber_inner,fiber_inner u v]
    exact sum_congr rfl fun y _ => U.preserve (fiber u y) (fiber v y)

end ParityComposition
