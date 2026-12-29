module

public import Proofs.Degree

/-! A query on the disjoint union is the product of a free controlled
gate on the auxiliary input and a query on the retained input. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A B D : Type} [Fintype W] [Fintype A] [Fintype B]

def Oracle.reindex (P : Oracle A W) (f : B → A) (hf : Function.Injective f) : Oracle B W where
  part i := P.part (f i)
  adj _ := P.adj _
  idem _ := P.idem _
  disjoint _ _ h := P.disjoint _ _ (hf.ne h)

def Oracle.panel (P : Oracle A W) (B : Type) [Fintype B] : Oracle A (Cube B × W) where
  part i := liftOp B (P.part i)
  adj i u v := by
    rw [fiber_inner,fiber_inner u]
    exact sum_congr rfl fun y _ => P.adj i (fiber u y) (fiber v y)
  idem i v := by
    ext z
    exact congrFun (P.idem i (fiber v z.1)) z.2
  disjoint i j h v := by
    ext z
    exact congrFun (P.disjoint i j h (fiber v z.1)) z.2

theorem fiber_step (P : Oracle A W) (x : Cube A) (u : Vec (Cube B × W)) (y : Cube B) :
    fiber ((P.panel B).step x u) y = P.step x (fiber u y) := by
  ext i
  simp only [fiber,Oracle.step,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  rfl

variable (P : Oracle (A ⊕ B) W)

def X := P.reindex Sum.inl Sum.inl_injective
def Y := P.reindex Sum.inr Sum.inr_injective

theorem separated (x : Cube A) (y : Cube B) (v : Vec W) :
    P.step (combine x y) v = (Y P).step y ((X P).step x v) := by
  have he (j : B) : (Y P).part j ((X P).step x v) = (Y P).part j v := by
    rw [Oracle.step,map_add,map_sum]
    have h (i : A) : (Y P).part j ((X P).part i v)=0 :=
      P.disjoint (.inr j) (.inl i) (by simp) v
    simp [h]
  conv => rhs;rw [Oracle.step]
  rw [Oracle.step,Fintype.sum_sum_type]
  simp only [he]
  rw [Oracle.step,add_assoc]
  rfl

def control (P : Oracle B W) : Gate (Cube B × W) where
  act :=
    { toFun := fun u p => P.step p.1 (fiber u p.1) p.2
      map_add' := by
        intro u v;ext i
        exact congrFun (map_add (P.gate i.1).act (fiber u i.1) (fiber v i.1)) i.2
      map_smul' := by
        intro c u;ext i
        exact congrFun (map_smul (P.gate i.1).act c (fiber u i.1)) i.2 }
  preserve u v := by
    rw [fiber_inner,fiber_inner u v]
    exact sum_congr rfl fun y _ => (P.gate y).preserve _ _

theorem control_raise (h : Vec (Cube B)) (R : Oracle B W) (n : ℕ)
    (u : Vec (Cube B × W)) (hu : u ∈ (flag h W).level n) :
    (control R).act u ∈ (flag h W).level (n+1) := by
  let S := flag h W
  let v (i : B) := liftOp B (R.part i) u
  have e : (control R).act u = u + ∑ i, ((fun p => sign (p.1 i)*v i p) - v i) := by
    ext p
    change R.step p.1 (fiber u p.1) p.2 = _
    simp only [Oracle.step,Pi.add_apply,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,sub_mul,one_mul]
    rfl
  rw [e]
  refine (S.level _).add_mem (S.mono (Nat.le_succ _) hu) ((S.level _).sum_mem fun i _ => ?_)
  have hv : v i ∈ S.level n := lifted h _ hu
  exact (S.level _).sub_mem (raised h hv i) (S.mono (Nat.le_succ _) hv)

omit [Fintype A] in
theorem control_fix (i : A) (v : Vec (Cube B × W)) :
    (control (Y P)).act (((X P).panel B).part i v) = ((X P).panel B).part i v := by
  ext p
  have h (j : B) : (Y P).part j ((X P).part i (fiber v p.1)) = 0 :=
    P.disjoint (.inr j) (.inl i) (by simp) _
  change (Y P).step p.1 ((X P).part i (fiber v p.1)) p.2 = _
  rw [Oracle.step]
  simp only [h,smul_zero,sum_const_zero,add_zero]
  rfl

variable (h : Vec (Cube B))
def coherent (U : CircuitFn (A ⊕ B) W) (x : Cube A) (v : Vec W) (p : Cube B × W) :=
  h p.1 * U (combine x p.1) v p.2

omit [Fintype A] in
theorem coherent_free (U : CircuitFn (A ⊕ B) W) (G : Gate W) :
    coherent h (fun z v => G.act (U z v)) =
    fun x v => (liftGate B G).act (coherent h U x v) := by
  ext x v p
  exact congrFun (map_smul G.act (h p.1) (U (combine x p.1) v)).symm p.2

theorem coherent_query (U : CircuitFn (A ⊕ B) W) :
    coherent h (fun z v => P.step z (U z v)) =
    fun x v => (control (Y P)).act (((X P).panel B).step x (coherent h U x v)) := by
  ext x v p
  let z := combine x p.1
  change h p.1 * P.step z (U z v) p.2 =
    (Y P).step p.1 (fiber (((X P).panel B).step x (coherent h U x v)) p.1) p.2
  rw [fiber_step,← separated]
  exact congrFun (map_smul (P.gate z).act (h p.1) (U z v)).symm p.2

theorem schedule {t : ℕ} {U : CircuitFn (A ⊕ B) W} (hU : Circuit (A ⊕ B) W t U) :
    Nonempty (Frontier (flag h W) (insert h) t (coherent h U)) := by
  induction hU with
  | start => exact ⟨Frontier.init _ _ (inserted h)⟩
  | free _ G ih =>
    rw [coherent_free]
    exact ⟨ih.some.free (liftGate B G) (fun _ _ => lifted h _)⟩
  | query _ Q ih =>
    rw [coherent_query]
    refine ih.some.update _ _ (fun n i u hu => lifted h _ hu) (control_raise h _) (map_zero _) ?_
    intro n i v hv
    rw [control_fix]
    exact lifted h _ hv

end ParityComposition
