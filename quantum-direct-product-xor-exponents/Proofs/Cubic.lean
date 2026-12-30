module
public import Proofs.Numerals

public import Proofs.CubicLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sharp query complexity for small fixed error, with the integer
minimum taken over genuine signed decision measurements. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Layers Filter Topology Clock
open scoped Classical
variable {X A Y : Type} [Fintype A] {enc : X → Cube A} {F : Vec X} {D : ℝ}

attribute [local instance] DirectProduct.twoAtLeastTwo in
def budgets (enc : X → Cube A) (F : Vec X) (ε : ℝ) (k : ℕ) : Set ℕ :=
  {q | ∃ f,Decision enc k q f ∧ ∀ w,1-2*ε ≤ (∏ i,F (w i))*f w}

attribute [local instance] DirectProduct.twoAtLeastTwo in
def cubicCost (enc : X → Cube A) (F : Vec X) (D : ℝ) :=
  ∃ ε₀ : ℝ,0 < ε₀ ∧ ∀ ε : ℝ,0 < ε → ε < ε₀ → ∃ c C : ℝ,0 < c ∧ 0 < C ∧
    ∀ᶠ k in atTop,∃ q,IsLeast (budgets enc F ε k) q ∧
      D*k/2 + c*third k ≤ q ∧ (q:ℝ) ≤ D*k/2 + C*third k

def cubicUpper (enc : X → Cube A) (F : Vec X) (D : ℝ) :=
  ∀ ε : ℝ,0 < ε → ∃ K : ℝ,0 < K ∧ ∀ᶠ k in atTop,
    ∃ t : ℕ,(t:ℝ) ≤ D*k + K*third k ∧ ∃ f,Transition enc k t f ∧
      ∀ x,1-ε ≤ (∏ i,F (x i))*f x

def cubicObstruction (enc : X → Cube A) (F : Vec X) (D : ℝ) :=
  ∃ δ γ : ℝ,0 < δ ∧ 0 < γ ∧ ∀ᶠ k in atTop,∀ t : ℕ,(t:ℝ) ≤ D*k+δ*third k →
    ∀ f : Word X k → ℝ,Transition enc k t f → ∃ w,(∏ i,F (w i))*f w < 1-γ

omit [Fintype A] in
theorem cubicObstruction.restrict {sub : Y → X}
    (h : cubicObstruction (enc ∘ sub) (F ∘ sub) D) : cubicObstruction enc F D := by
  obtain ⟨δ,γ,hd,hg,hh⟩ := h
  refine ⟨δ,γ,hd,hg,?_⟩
  filter_upwards [hh] with k hk
  intro t ht f hf
  have he : Transition (enc ∘ sub) k t (fun w => f (sub ∘ w)) := by
    obtain ⟨I,_,u,b,hu,hb,e⟩ := hf
    exact ⟨I,inferInstance,u,b,hu,hb,fun w => e (sub ∘ w)⟩
  obtain ⟨w,hw⟩ := hk t ht _ he
  exact ⟨sub ∘ w,hw⟩

theorem cubic_cost (hu : cubicUpper enc F D) (hl : cubicObstruction enc F D) :
    cubicCost enc F D := by
  obtain ⟨δ,γ,hd,hg,hh⟩ := hl
  refine ⟨γ/2,by positivity,fun ε he he' => ?_⟩
  obtain ⟨K,hK,hs⟩ := hu (2*ε) (by positivity)
  refine ⟨δ/2,K/2+1,by positivity,by positivity,?_⟩
  filter_upwards [hh,hs,eventually_gt_atTop 0] with k hk h hn
  obtain ⟨t,ht,f,hf,hw⟩ := h
  have hb : (t+1)/2 ∈ budgets enc F ε k :=
    ⟨f,measurement.mp (two_way.mpr (hf.pad (by omega))),hw⟩
  have hem : (budgets enc F ε k).Nonempty := ⟨_,hb⟩
  let q := sInf (budgets enc F ε k)
  have hq : IsLeast (budgets enc F ε k) q :=
    ⟨Nat.sInf_mem hem,fun _ => Nat.sInf_le⟩
  refine ⟨q,hq,?_,?_⟩
  · obtain ⟨g,hm,hg'⟩ := hq.1
    by_contra! h
    obtain ⟨w,hw'⟩ := hk (2*q) (by push_cast;linarith) g (two_way.mp (measurement.mpr hm))
    linarith [hg' w]
  have hq' := hq.2 hb
  have hc : (2:ℝ)*q ≤ t+1 := by exact_mod_cast (show 2*q ≤ t+1 by omega)
  linarith [third_ge hn]

namespace Layers
variable {n h b : ℕ}

theorem layer_obstruction (hn : b+2*h=n) (hb : 0 < b) (hh : 0 < h) :
    cubicObstruction (code (n:=n) (h:=h)) target (exponent b h) := by
  let _ := layer_nonempty (h:=h) (n:=n) (by omega)
  obtain ⟨δ,γ,hd,hg,he⟩ := layer_lower hn hb hh
  refine ⟨δ,γ,hd,hg,?_⟩
  filter_upwards [he] with k hk
  intro t ht f hf
  by_contra! h
  exact (hk t ht f hf).not_ge (Bend.mean_ge h)

theorem layer_cubic (hn : b+2*h=n) (hb : 0 < b) (hh : 0 < h) :
    cubicCost (code (n:=n) (h:=h)) target (exponent b h) := by
  refine cubic_cost ?_ (layer_obstruction hn hb hh)
  intro ε he
  obtain ⟨K,hK,ha⟩ := layer_protocol hn hb he
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact ha k hk

end Layers
end DirectProduct
