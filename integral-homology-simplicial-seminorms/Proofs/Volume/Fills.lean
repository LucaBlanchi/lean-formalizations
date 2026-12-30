module
public import Proofs.Volume.Straighten
public import Proofs.TorusPower
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Obstruction

lemma fills : ∃ w, Bar.bd E 2 w = mark meridian longitude := by
  change mark meridian longitude ∈ LinearMap.range (Bar.bd E 2).toLinearMap
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  let L (x y : E) := f (averaged ![1,x,x*y])
  have e (x y z : E) : L y z - L (x*y) z + L x (y*z) - L x y = 0 := by
    have hh : f (Bar.bd E 2 (tile x y z)) = 0 := hk ⟨tile x y z,rfl⟩
    rw [tile_boundary,map_sub,map_add,map_sub] at hh
    exact hh
  apply hf
  rw [mark,map_sub]
  exact sub_eq_zero.mpr (straighten L e)

lemma fills_powers (n : ℕ) : ∃ w, Bar.bd E 2 w = mark (meridian^(n+1)) longitude := by
  obtain ⟨w,hw⟩ := fills
  obtain ⟨v,hv,_⟩ := unfold_power commute_tc n
  exact ⟨v+((n:ℝ)+1) • w,by rw [map_add,map_smul,hw,hv,sub_add_cancel]⟩

end ZeroSeminorm.Vol
