module
public import Proofs.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Testing circuit amplitudes on matrix tuples. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe

def run (D : Option A → Op H) (l : List (Option A)) : Op H :=
  List.foldr (fun i z => (D i).comp z) LinearMap.id l

omit [Fintype H] [Fintype A] in
theorem run_apply (D : Option A → Op H) (l : List (Option A)) (v : Vec H) :
    run D l v = runWord D l v := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (D i) ih

def observe (u : Vec H) (D : Option A → Op H) (l : List (Option A)) (y : H → Vec W) :=
  ∑ h, inner u (run D l (basis h)) • y h

omit [Fintype W] [Fintype A] in
theorem read (u : Vec H) (D : Option A → Op H) (l : List (Option A)) (y : H → Vec W) (j : W) :
    observe u D l y j = inner u (runWord D l (col y j)) := by
  have e : col y j = ∑ z, y z j • basis z := by ext; simp [col,Finset.sum_apply,basis]
  rw [← run_apply,e,map_sum,sum_right]
  simp [observe,Finset.sum_apply,mul_comm]

omit [Fintype W] [Fintype A] in
theorem read_layer (u : Vec H) (D : Option A → Op H) (l : List (Option A)) (y : H → Vec W)
    (i : Option A) :
    observe u D l (layer (D i) y) = observe u D (l ++ [i]) y := by
  ext j
  rw [read,read]
  simp [runWord,show col (layer (D i) y) j = D i (col y j) from rfl]

theorem read_control (P : Oracle A W) (u : Vec H) (D : Option A → Op H)
    (l : List (Option A)) (y : H → Vec W) :
    observe u D l (control P D y) = ∑ i, sector P i (observe u D (l ++ [i]) y) := by
  simp only [← read_layer]
  simp only [observe,control,map_sum,map_smul,Finset.smul_sum]
  exact sum_comm

theorem test_state {U : CircuitFn A W} (h : Circuit A W q U) (a : Vec W) (ha : inner a a = 1)
    (u v : Vec H) (D : Option A → Op H) (μ : Vec (Cube A)) (hc : contractive D)
    (he : ∀ l : List (Option A), l.length = t → inner u (runWord D l v) = inner μ (word l)) :
    ∃ y : H → Vec W, energy y ≤ inner v v ∧
      ∀ l : List (Option A), l.length + q = t →
        observe u D l y = ∑ x, (μ x*word l x) • U x a := by
  induction h with
  | start =>
    refine ⟨fun h => v h • a, ?_,fun l hl => ?_⟩
    · simp [energy,ha]; exact le_rfl
    ext j
    rw [read,show col (fun h => v h • a) j = a j • v from by ext;simp [col,mul_comm],
      ← run_apply,map_smul,scale_right,run_apply,he _ (by simpa using hl)]
    simp [inner,Finset.sum_apply,mul_sum,mul_comm]
  | free _ G ih =>
    obtain ⟨y,h,k⟩ := ih
    refine ⟨fun i => G.act (y i),by simpa only [energy,G.preserve] using h,fun l hl => ?_⟩
    have e := congrArg G.act (k l hl)
    simpa only [observe,map_sum,map_smul] using e
  | @query q U _ P ih =>
    obtain ⟨y,h,k⟩ := ih
    refine ⟨_,(control_le P hc y).trans h,fun l hl => ?_⟩
    rw [read_control]
    have hk (i : Option A) := k (l ++ [i]) (by simp; omega)
    simp only [hk,
      map_sum,map_smul,← sector_step,Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by simp [word,smul_smul,mul_assoc]

theorem output_le (u : Vec H) (y : H → Vec W) (b : Vec W) (hb : inner b b = 1) :
    |inner b (∑ h, u h • y h)| ≤ (inner u u + energy y)/2 := by
  rw [sum_right]
  have e (i : H) : |inner b (u i • y i)| ≤ (u i * u i + inner (y i) (y i))/2 := by
    have h := pos (u i • b + y i)
    have k := pos (u i • b - y i)
    simp only [add_left,add_right,sub_left,sub_right,scale_left,scale_right,hb,symm (y i) b] at h k
    rw [scale_right]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun i _ => e i))
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,energy]
  exact le_rfl

theorem unit_bound {f : Cube A → Bool} (h : L₀ f ≤ t) :
    fcbLE (fun x => sign (f x)) t 1 := by
  intro H _ u v D μ hc huv _ ht
  obtain ⟨W,hw,U,a,b,hU,ha,hb,hf⟩ := exact_L f
  obtain ⟨y,hy,he⟩ := test_state (hU.pad h) a ha u v D μ hc ht
  have eq := congrArg (inner b) (he [] (by simp))
  simp only [observe,run,List.foldr_nil,LinearMap.id_apply,basis_right,sum_right,hf,
    word,List.map_nil,List.prod_nil,mul_one,scale_right,hb] at eq
  have m := output_le u y b hb
  simp only [sum_right,scale_right] at m
  rw [eq,huv] at m
  rw [one_mul]
  exact m.trans (by linarith)

end Probe
end ParityComposition
