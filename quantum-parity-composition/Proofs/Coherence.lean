module

public import Proofs.Circuits

/-! Controlled queries, idle workspace, and products of amplitudes. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A I : Type} [Fintype W] [Fintype A] [Fintype I] {q r : ℕ}

def lane (u : Vec (I × W)) (i : I) (j : W) := u (i,j)

theorem lane_inner (u v : Vec (I × W)) :
    inner u v = ∑ i, inner (lane u i) (lane v i) := Fintype.sum_prod_type _

def lanes (P : I → Op W) : Op (I × W) where
  toFun := fun u i => P i.1 (lane u i.1) i.2
  map_add' u v := by
    ext i
    exact congrFun (map_add (P i.1) (lane u i.1) (lane v i.1)) i.2
  map_smul' c v := by
    ext i
    exact congrFun (map_smul (P i.1) c (lane v i.1)) i.2

def gates (G : I → Gate W) : Gate (I × W) where
  act := lanes fun i => (G i).act
  preserve u v := by
    rw [lane_inner,lane_inner u v]
    exact sum_congr rfl fun i _ => (G i).preserve (lane u i) (lane v i)

def multiplex (P : I → Oracle A W) : Oracle A (I × W) where
  part j := lanes fun i => (P i).part j
  adj j u v := by
    rw [lane_inner,lane_inner u]
    exact sum_congr rfl fun i _ => (P i).adj j (lane u i) (lane v i)
  idem j v := by ext i;exact congrFun ((P i.1).idem j (lane v i.1)) i.2
  disjoint j k h v := by ext i;exact congrFun ((P i.1).disjoint j k h (lane v i.1)) i.2

theorem multiplex_step (P : I → Oracle A W) (x : Cube A) (v : Vec (I × W)) (i : I) :
    lane ((multiplex P).step x v) i = (P i).step x (lane v i) := by
  ext j
  simp only [lane,Oracle.step,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  rfl

def bundle (U : I → CircuitFn A W) : CircuitFn A (I × W) :=
  fun x v i => U i.1 x (lane v i.1) i.2

theorem bundled (U : I → CircuitFn A W) (h : ∀ i, Circuit A W q (U i)) :
    Circuit A (I × W) q (bundle U) := by
  induction q generalizing U with
  | zero =>
    choose G hG using fun i => (h i).constant
    convert (Circuit.start (A:=A)).free (gates G) using 1
    ext x v i
    exact congrFun (hG i.1 x (lane v i.1)) i.2
  | succ q ih =>
    choose Y P G hY he using fun i => (h i).ends
    convert ((ih Y hY).query (multiplex P)).free (gates G) using 1
    ext x v i
    change U i.1 x (lane v i.1) i.2 =
      (G i.1).act (lane ((multiplex P).step x (bundle Y x v)) i.1) i.2
    rw [he,multiplex_step]
    rfl

def permutation (e : W ≃ I) (G : Gate W) : Gate I where
  act :=
    { toFun := fun u i => G.act (u ∘ e) (e.symm i)
      map_add' := by
        intro u v;ext i
        exact congrFun (map_add G.act (u ∘ e) (v ∘ e)) _
      map_smul' := by
        intro c u;ext i
        exact congrFun (map_smul G.act c (u ∘ e)) _ }
  preserve u v := by
    refine (e.symm.sum_comp (fun i => G.act (u ∘ e) i * G.act (v ∘ e) i)).trans ?_
    exact (G.preserve _ _).trans (e.sum_comp fun i => u i*v i)

def rearrange (e : W ≃ I) (P : Oracle A W) : Oracle A I where
  part j :=
    { toFun := fun u i => P.part j (u ∘ e) (e.symm i)
      map_add' := by
        intro u v;ext i
        exact congrFun (map_add (P.part j) (u ∘ e) (v ∘ e)) _
      map_smul' := by
        intro c u;ext i
        exact congrFun (map_smul (P.part j) c (u ∘ e)) _ }
  adj j u v := by
    rw [inner,inner,← e.sum_comp]; conv_rhs => rw [← e.sum_comp]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,e.symm_apply_apply]
    exact P.adj j (u ∘ e) (v ∘ e)
  idem j v := by
    ext i
    simp [Function.comp_def,P.idem]
  disjoint j k h v := by
    ext i
    simp [Function.comp_def,P.disjoint j k h]

theorem Circuit.change {U : CircuitFn A W} (h : Circuit A W q U) (e : W ≃ I) :
    Circuit A I q (fun x v => U x (v ∘ e) ∘ e.symm) := by
  induction h with
  | start =>
    convert (Circuit.start (A:=A) (W:=I)) using 1
    ext;simp
  | free _ G ih =>
    convert ih.free (permutation e G) using 1
    ext;simp [permutation,Function.comp_def]
  | query _ P ih =>
    convert ih.query (rearrange e P) using 1
    ext;simp [Oracle.step,rearrange,Function.comp_def,Finset.sum_apply]

def tensor (u : Vec W) (v : Vec I) (i : W × I) := u i.1*v i.2

theorem tensor_inner (u a : Vec W) (v b : Vec I) :
    inner (tensor u v) (tensor a b) = inner u a * inner v b := by
  unfold inner tensor
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem Circuit.rows {U : CircuitFn A W} (h : Circuit A W q U) (I : Type) [Fintype I] :
    ∃ V, Circuit A (I × W) q V ∧ ∀ x a b, V x (tensor a b) = tensor a (U x b) := by
  refine ⟨_,bundled (fun _ : I => U) (fun _ => h),fun x a b => ?_⟩
  obtain ⟨G,he⟩ := h.gate x
  ext i
  change U x (a i.1 • b) i.2 = a i.1*U x b i.2
  rw [he,he,map_smul];rfl

theorem Circuit.columns {U : CircuitFn A W} (h : Circuit A W q U) (I : Type) [Fintype I] :
    ∃ V, Circuit A (W × I) q V ∧ ∀ x a b, V x (tensor a b) = tensor (U x a) b := by
  obtain ⟨V,hV,he⟩ := h.rows I
  let e := Equiv.prodComm I W
  refine ⟨_,hV.change e,fun x a b => ?_⟩
  have eq (a : Vec W) : tensor a b ∘ e = tensor b a := by ext;simp [e,tensor,mul_comm]
  change V x (tensor a b ∘ e) ∘ e.symm = _
  rw [eq,he]
  ext;simp [e,tensor,mul_comm]

end ParityComposition
