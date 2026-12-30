module

public import Proofs.ScaledGroups
public import Proofs.SurfaceFamily

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

open Machine

theorem retracts {E : ℕ → ℕ → Prop} (hw : WordModel E) : Retracts E := by
  obtain ⟨Y,_,_,X,H,_,π,ρ,v,hr,hm,he,hf⟩ := Surface.simultaneous hw
  obtain ⟨A,_,_,j,h⟩ := exists_localized
  obtain ⟨d,hd⟩ := scales h
  obtain ⟨r,hr'⟩ := extend_aut h
  refine ⟨Y,inferInstance,inferInstance,fun k => ρ (v k),A,inferInstance,inferInstance,
    j,d,hf,h,hd,?_⟩
  intro K _ _ _ hk δ
  exact ⟨on_K Y δ,proj Y δ,retract Y δ,fun i => representation hd r δ (ρ (v i)),
    on_left δ,on_right δ,proj_eq δ,fun _ => rfl,fun _ => act_integral hd hr',
    groups h hd hr' δ hk hm hr v hf.2.1 he⟩

theorem universal_retracts : ∃ E, Universal E ∧ WordModel E ∧ Surface.Both E ∧ Retracts E := by
  obtain ⟨E,hu,hw,hb⟩ := Surface.universal_both
  exact ⟨E,hu,hw,hb,retracts hw⟩

end ProfiniteFibres.Dilation
