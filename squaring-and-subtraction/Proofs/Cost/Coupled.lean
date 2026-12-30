module

public import Proofs.Cost.Trial
import Mathlib.Tactic.Positivity

/-! Couple trials at distinct heights. An earlier projected circuit
represents an integer on a grid coarser than every later error. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset Polynomial

variable {p : ℤ[X]} {a C t k : ℕ} {u b v c : ℕ → ℕ} {w z : Word}
    {K : Mask} {S : Finset ℕ} {V : ℕ → ℕ → ℕ} {W : ℕ → Word}

lemma same_scale (h : Trial p C t u w) (g : Trial p C a v z)
    (eq : shape (budget C) u (t+C) w = shape (budget C) v (a+C) z)
    (f : ∀ j ∈ labels (rank u (t+C)), K j = true → param u w j = param v z j)
    (hb : Masked u b (t+C) w K) (hc : Masked v c (a+C) z K) :
    scale b (t+C) = scale c (a+C) := by
  have r := (shape_eq h.plays g.plays h.few g.few eq).1
  have d := (hb.circuit h.chain h.plays).unique
    (common_circuit h.plays g.plays h.few g.few eq g.chain hc) f _ le_rfl
  rw [trace_eq (fun _ hi => hb.squares hi) le_rfl,r,
    trace_eq (fun _ hi => hc.squares hi) le_rfl] at d
  exact d

lemma compare_trials (h : Trial p C t u w) (hb : Masked u b (t+C) w K)
    (g : ∀ i ∈ S, Trial p C i (V i) (W i))
    (eq : ∀ i ∈ S, shape (budget C) u (t+C) w = shape (budget C) (V i) (i+C) (W i))
    (f : ∀ j ∈ labels (rank u (t+C)),
      Split S (k+(C+1)) K (param u w) (param u w) (fun i => param (V i) (W i)) j)
    (small : 2*S.card ≤ 2^k) :
    Blend S (scale u (t+C)) (scale b (t+C)) (fun i => scale (V i) (i+C)) := by
  have r (i : ℕ) (hi : i ∈ S) :=
    (shape_eq h.plays (g i hi).plays h.few (g i hi).few (eq i hi)).1
  have cmp := ((masked_full h.chain h.plays).circuit h.chain h.plays).compare
    (hb.circuit h.chain h.plays) (Z:=fun i => trace (V i) (V i))
    (fun i hi => common_circuit h.plays (g i hi).plays h.few (g i hi).few (eq i hi)
      (g i hi).chain (masked_full (g i hi).chain (g i hi).plays))
    f small (fun _ hj => (trace_bounds h.chain h.mono h.two h.lower hj).1.2)
    (fun i hi j hj => by
      have a' := g i hi
      have d' := trace_bounds a'.chain a'.mono a'.two a'.lower (hj.trans_eq (r i hi))
      exact ⟨d'.1.1,d'.2⟩)
  rw [trace_eq (a:=u) (b:=u) (r:=t+C) (fun _ _ x => x) le_rfl,
    trace_eq (fun _ hi => hb.squares hi) le_rfl] at cmp
  refine blend_congr cmp (fun i hi => ?_)
  rw [r i hi]
  exact trace_eq (fun _ _ x => x) le_rfl

lemma exact_projection (h : Trial p C t u w) (g : Trial p C a v z)
    (hp : p.Monic) (hd : 0 < p.natDegree) (ht : a+C+2 ≤ t)
    (hb : Masked u b (t+C) w K) (hc : Masked v c (a+C) z K)
    (same : scale b (t+C) = scale c (a+C))
    (mix : Blend S (scale u (t+C)) (scale b (t+C)) (fun i => scale (V i) (i+C)))
    (hs : S.Nonempty) (tr : ∀ i ∈ S, Trial p C i (V i) (W i))
    (gap : ∀ i ∈ S, a+C+2 ≤ i) :
    b (t+C) = tower t^p.natDegree := by
  obtain ⟨pb,lb⟩ := hb.le h.chain h.plays le_rfl
  obtain ⟨pc,lc⟩ := hc.le g.chain g.plays le_rfl
  have le : scale b (t+C) ≤ scale u (t+C) :=
    div_le_div_of_nonneg_right (lg_mono pb lb) (by positivity)
  have cut := blend_near hs mix le (radius_pos a C) (h.near hp hd ht)
    (fun i hi => (tr i hi).near hp hd (gap i hi))
  rw [same] at cut
  have ec := isolate pc (lc.trans ((le_high le_rfl).trans (g.chain.size le_rfl))) cut
  have e : scale b (t+C) = center p.natDegree C := by
    rw [same,scale,ec,center_eq]
  rw [scale,←center_eq _ _ t] at e
  exact lg_inj pb (Nat.pow_pos ((by decide : 0 < 2).trans_le (tower_big _)))
    (by field_simp at e;exact e)

lemma late_mask (h : Trial p C t u w) (g : Trial p C a v z)
    (eq : shape (budget C) u (t+C) w = shape (budget C) v (a+C) z)
    (f : ∀ j ∈ labels (rank u (t+C)), K j = true → param u w j = param v z j)
    (hb : Masked u b (t+C) w K) :
    Shadow u b (t+C) (a+C) := by
  apply hb.shadow h.chain h.plays h.mono
  intro i hi ne lo
  by_contra! e
  have r := (shape_eq h.plays g.plays h.few g.few eq).1
  have l : rank u i < rank u (t+C) := by
    have := rank_mono u hi
    rw [rank_step,ite_eq_right ne] at this
    exact this
  have e' := f (rank u i,2) (mem_product.mpr ⟨mem_range.mpr l,mem_range.mpr (show 2 < 3 by decide)⟩)
    (by simpa using e)
  change pos u (rank u i)+1 = pos v (rank u i)+1 at e'
  have p := pos_spec l
  have a' := (pos_spec (l.trans_eq r)).1
  have ip : i = pos u (rank u i) := by
    rcases lt_trichotomy i (pos u (rank u i)) with t'|t'|t'
    · have := rank_mono u t'
      rw [rank_step,ite_eq_right ne,p.2.2.2] at this
      omega
    · exact t'
    have := rank_mono u t'
    rw [rank_step,ite_eq_right p.2.2.1,p.2.2.2] at this
    omega
  omega

end AMC.Cost
