module

public import AiMath.LittlewoodExposure
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical BigOperators

def followsExposure : {m : ℕ} → Exposure m → (Fin m → Fin 4) → Prop
  | _, .leaf a, _ => a=true
  | _, .node _ ps ch, w => w 0 ∈ ps ∧ followsExposure (ch (w 0)) (fun i => w i.succ)

def activeCountExposure : {m : ℕ} → Exposure m → (Fin m → Fin 4) → ℕ
  | _, .leaf _, _ => 0
  | _, .node a _ ch, w => activeCountExposure (ch (w 0)) (fun i => w i.succ) + if a then 1 else 0

/-- Split full choice words that pass all tests and satisfy any prescribed
condition on the activity count. -/
noncomputable def exposureNodeSelectedEquiv {m : ℕ} (a : Bool)
    (ps : Finset (Fin 4)) (ch : Fin 4 → Exposure m) (q : ℕ → Bool) :
    {w : Fin (m+1) → Fin 4 // followsExposure (.node a ps ch) w ∧
      q (activeCountExposure (.node a ps ch) w)=true} ≃
    (Σ i : ps, {v : Fin m → Fin 4 // followsExposure (ch i.val) v ∧
      q (activeCountExposure (ch i.val) v + if a then 1 else 0)=true}) where
  toFun w := ⟨⟨w.val 0,w.property.1.1⟩,
    ⟨fun i => w.val i.succ,w.property.1.2,w.property.2⟩⟩
  invFun p := ⟨Fin.cons (α:=fun _ => Fin 4) p.1.val p.2.val, by
    change (p.1.val ∈ ps ∧ followsExposure (ch p.1.val) p.2.val) ∧
      q (activeCountExposure (ch p.1.val) p.2.val + if a then 1 else 0)=true
    exact ⟨⟨p.1.property,p.2.property.1⟩,p.2.property.2⟩⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨i,hi⟩,⟨v,hv⟩⟩
    rfl

/-- Each entry of the activity-count list represents exactly one accepted
full word. Repeated counts retain their proper multiplicities. -/
theorem exposure_selected_card {m : ℕ} (t : Exposure m) (q : ℕ → Bool) :
    Fintype.card {w : Fin m → Fin 4 // followsExposure t w ∧ q (activeCountExposure t w)=true} =
      ((paths t).filter q).length := by
  induction t generalizing q with
  | leaf a =>
    cases a <;> cases h : q 0 <;> simp [followsExposure, activeCountExposure, paths, h]
  | @node m a ps ch ih =>
    calc
      _ = Fintype.card (Σ i : ps, {v : Fin m → Fin 4 // followsExposure (ch i.val) v ∧
          q (activeCountExposure (ch i.val) v + if a then 1 else 0)=true}) :=
        Fintype.card_congr (exposureNodeSelectedEquiv a ps ch q)
      _ = ∑ i : ps, ((paths (ch i.val)).filter (fun k => q (k + if a then 1 else 0))).length := by
        rw [Fintype.card_sigma]
        apply Finset.sum_congr rfl
        intro i _
        exact ih i.val (fun k => q (k + if a then 1 else 0))
      _ = ∑ i ∈ ps, ((paths (ch i)).filter (fun k => q (k + if a then 1 else 0))).length :=
        Finset.sum_coe_sort ps (fun i => ((paths (ch i)).filter
          (fun k => q (k + if a then 1 else 0))).length)
      _ = _ := by
        simp [paths, List.filter_flatMap, List.filter_map, List.length_flatMap, Function.comp_def]

/-- The adaptive tail bound is valid on the complete unconditioned word
space, rather than only on a recursively defined list of passing paths. -/
theorem adaptive_full_word_tail {m : ℕ} (t : Exposure m) (hv : Valid t) (r : ℕ) :
    2^r * Fintype.card {w : Fin m → Fin 4 // followsExposure t w ∧ r≤activeCountExposure t w} ≤
      4^m := by
  have hc := exposure_selected_card t (fun k => decide (r≤k))
  simp only [decide_eq_true_eq] at hc
  rw [hc]
  exact adaptive_tail t hv r

#print axioms exposure_selected_card
#print axioms adaptive_full_word_tail
end AiMath.Littlewood
