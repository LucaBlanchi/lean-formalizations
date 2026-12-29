module
public import Proofs.Orbit
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] {Q U : Set G} {w : G → ℝ} {a : ℝ}

def letters (Q : Set G) (l : List G) := ∀ g ∈ l, g ∈ Q
def cost (w : G → ℝ) (l : List G) := (l.map w).sum
def reach (U Q : Set G) (w : G → ℝ) (a : ℝ) (x : G) : Set ℝ :=
  {r | r = 0 ∨ ∃ l : List G, letters Q l ∧ x ∈ l.prod • U ∧ r = 1 - cost w l/a}
def ramp (U Q : Set G) (w : G → ℝ) (a : ℝ) (x : G) := sSup (reach U Q w a x)

structure Cut (U Q : Set G) (w : G → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  nonneg : ∀ g ∈ Q, 0 ≤ w g
  sym : ∀ g ∈ Q, g⁻¹ ∈ Q ∧ w g⁻¹ = w g
  inside : ∀ l, letters Q l → cost w l < a → l.prod ∈ U

omit [Group G] in theorem cost_nonneg (h : ∀ g ∈ Q, 0 ≤ w g) {l : List G} (p : letters Q l) : 0 ≤ cost w l :=
  List.sum_nonneg fun _ e => by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp e
    exact h g (p g hg)

namespace Cut
variable (h : Cut U Q w a)
include h

theorem bound (x : G) : ∀ r ∈ reach U Q w a x, r ≤ 1 := by
  rintro r (rfl|⟨l,p,_,rfl⟩)
  · exact zero_le_one
  exact sub_le_self _ (div_nonneg (cost_nonneg h.nonneg p) h.pos.le)

theorem low (x : G) : 0 ≤ ramp U Q w a x := le_csSup ⟨1,h.bound x⟩ (.inl rfl)

theorem high (x : G) : |ramp U Q w a x| ≤ 1 := by
  rw [abs_of_nonneg (h.low x)]
  exact csSup_le ⟨0,.inl rfl⟩ (h.bound x)

theorem flat {x : G} (hx : x ∈ U) : ramp U Q w a x = 1 := by
  refine le_antisymm (abs_le.mp (h.high x)).2 (le_csSup ⟨1,h.bound x⟩ ?_)
  exact .inr ⟨[],by simp [letters],by simpa,by simp [cost]⟩

theorem off (x : G) (hx : x ∉ U*U) : ramp U Q w a x = 0 := by
  refine le_antisymm (csSup_le ⟨0,.inl rfl⟩ ?_) (h.low x)
  rintro r (rfl|⟨l,p,⟨y,hy,rfl⟩,rfl⟩)
  · exact le_rfl
  by_contra! e
  have lq : cost w l < a := by
    apply (div_lt_one h.pos).mp
    linarith
  exact hx ⟨_,h.inside l p lq,y,hy,rfl⟩

theorem step (q : G) (hq : q ∈ Q) (x : G) :
    ramp U Q w a x ≤ ramp U Q w a (q*x) + w q/a := by
  apply csSup_le ⟨0,.inl rfl⟩
  rintro r (rfl|⟨l,p,⟨y,hy,rfl⟩,rfl⟩)
  · exact add_nonneg (h.low _) (div_nonneg (h.nonneg _ hq) h.pos.le)
  have z : 1-cost w (q::l)/a ∈ reach U Q w a (q*(l.prod*y)) :=
    .inr ⟨q::l,by simp [letters,hq]; exact p,⟨y,hy,mul_assoc _ _ _⟩,rfl⟩
  have t := le_csSup (s := reach U Q w a (q*(l.prod*y))) ⟨1,h.bound _⟩ z
  change _ ≤ ramp U Q w a (q*(l.prod*y)) + _
  change _ ≤ ramp U Q w a (q*(l.prod*y)) at t
  rw [show cost w (q::l) = w q + cost w l from rfl,add_div] at t
  linarith

theorem lip (q : G) (hq : q ∈ Q) (x : G) :
    |ramp U Q w a (q*x)-ramp U Q w a x| ≤ w q/a := by
  have z := h.step q⁻¹ (h.sym q hq).1 (q*x)
  rw [inv_mul_cancel_left,(h.sym q hq).2] at z
  exact abs_le.mpr ⟨by linarith [h.step q hq x],by linarith⟩

theorem borel [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (o : IsOpen U) : Measurable (ramp U Q w a) := by
  apply measurable_of_Ioi
  intro b
  apply IsOpen.measurableSet
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨r,rh,br⟩ := exists_lt_of_lt_csSup (s := reach U Q w a x) ⟨0,.inl rfl⟩ hx
  rcases rh with rfl|⟨l,p,e,rfl⟩
  · exact ⟨univ,fun y _ => br.trans_le (h.low _),isOpen_univ,mem_univ _⟩
  refine ⟨l.prod • U,?_,o.smul _,e⟩
  intro y hy
  exact br.trans_le (le_csSup ⟨1,h.bound y⟩ (.inr ⟨l,p,hy,rfl⟩))
end Cut
end Gleason
