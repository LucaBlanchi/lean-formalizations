module

public import Proofs.LayerBlock
public import Proofs.LayerLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Global oracle contraction for the price operator. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n}


theorem eigen_good (hs : self B) {c : ℝ} (hc : 0 ≤ c) (hg : B g = c • g) : g ∈ good B := by
  intro w l hl hw
  have he := hs w g
  rw [hw,hg,dot_scale,scale_right] at he
  exact (mul_eq_zero.mp (show (l-c) * dot w g = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (ne_of_lt (by linarith))

theorem main_planes (hs : self B) (hB : Acts b z B)
    (hn : b+2*h=n) (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) (hg : Face S (j+1) g) (hi : i ∈ S) :
    g ∈ balancedSpace (good (loss i B z)) ∧
    offset (ratio b (j+1)) i g ∈ balancedSpace (good (loss i B z)) := by
  obtain ⟨ho,hd,ht,_⟩ := hg.raised hn hb hi hB
  have p := data (j:=j) hb hz hz'
  have l := block hs (hg.lower hB) hd (hg.high hB) ht ho (rotate_low p)
  have f : flip g ∈ good (loss i B z) ∧ offset (ratio b (j+1)) i (flip g) ∈ good (loss i B z) := by
    refine block hs (hg.high hB) ?_ ?_ ?_ ?_ (rotate_high p)
    · rwa [flip_offset]
    · rw [twice];exact hg.lower hB
    · rwa [flip_offset,twice]
    · rwa [flip_offset,flip_dot,twice]
  rw [flip_offset] at f
  exact ⟨⟨l.1,f.1⟩,⟨l.2,f.2⟩⟩

theorem extreme_plane (hs : self B) (hB : Acts b z B)
    (hn : b+2*h=n) (hz : 0 < z) (hz' : z ≤ 1) (hg : Face S 0 g) (hi : i ∈ S) :
    g ∈ balancedSpace (good (loss i B z)) := by
  have hg1 : B g = z • g := hg.lower hB
  have hf1 : B (flip g) = z⁻¹ • flip g := hg.high hB
  have ho : oracle i g = flip g := by
    rw [oracle,LinearMap.comp_apply,(hg.balanced hn).end_sign (by simpa using hg.count hn) hi]
  have he : oracle i (flip g) = g := by
    rw [oracle,LinearMap.comp_apply,commute,twice,(hg.balanced hn).end_sign (by simpa using hg.count hn) hi]
  constructor
  · apply eigen_good (loss_self hs i z) (c:=0) le_rfl
    change B g - z^2 • oracle i (B (oracle i g)) = _
    rw [ho,hf1,map_smul,he,smul_smul,show z^2*z⁻¹ = z by field_simp,hg1,sub_self,zero_smul]
  change flip g ∈ good (loss i B z)
  have hc : 0 ≤ z⁻¹ - z^2*z := by
    rw [sub_nonneg,le_inv_comm₀ (by positivity) hz]
    exact hz'.trans (one_le_inv₀ (by positivity) |>.mpr (by nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (sq_nonneg z)]))
  apply eigen_good (loss_self hs i z) hc
  change B (flip g) - z^2 • oracle i (B (oracle i (flip g))) = _
  rw [he,hg1,map_smul,ho,smul_smul,hf1,sub_smul]

theorem contraction (hs : self B) (hB : Acts b z B) (hr : ∀ x,B x ∈ W b z)
    (hn : b+2*h=n) (hb : 0 < b) (hz : 0 < z) (hz' : z ≤ 1) (i : Fin n) (v : Vec (Label n h)) :
    z^2*dot (B (oracle i v)) (oracle i v) ≤ dot (B v) v := by
  have hu : W (n:=n) (h:=h) b z ≤ good (loss i B z) := by
    refine cover hn hb i _ ?_ (fun _ _ _ hg hi => (main_planes hs hB hn hb hz hz' hg hi).2)
    intro S j g hg hi
    cases j with
    | zero => exact extreme_plane hs hB hn hz hz' hg hi
    | succ j => exact (main_planes hs hB hn hb hz hz' hg hi).1
  rw [←sub_nonneg,←loss_dot]
  apply positive_range (loss_self hs i z) _ v
  exact fun x => hu ((W b z).sub_mem (hr x)
    ((W b z).smul_mem _ (close_oracle hn hb i hB _ (hr _))))

end DirectProduct.Layers
