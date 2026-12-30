module

public import Proofs.TwistReg
public import Proofs.TwistLadder

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}
lemma Diagonal.first (h : Diagonal p ρ F) : Diagonal p ρ (first p F) := by
  intro a; funext x y
  cases y with
  | nil => exact (map_zero (op ρ a)).symm
  | cons g y =>
    rw [diag_app,res_apply,post_app,post_app,List.map_cons,Ordinary.first,map_mul,Ordinary.first]
    exact congrFun (h.val a (p g::x)) (g::y)

lemma alone (h : Diagonal p ρ F) (ht : T F = 0) (hz : ∀ x, F x [] = 0)
    (n : ℕ) : ∃ X, Diagonal p ρ X ∧ (∀ x, X x [] = 0) ∧ trim n (F - T X) = 0 := by
  induction n with
  | zero =>
    refine ⟨0,Diagonal.zero,fun _ => rfl,?_⟩
    rw [map_zero,sub_zero]
    funext x y; cases y <;> simp [trim_apply,crop,hz]
  | succ n ih =>
    obtain ⟨X,hX,hx,hv⟩ := ih
    let B := F - T X
    have hc : T B = 0 := by unfold B; rw [map_sub,ht,TT,sub_zero]
    have he := VBound.edge n hc
    change trim n B = 0 at hv
    rw [hv,map_zero,neg_zero,map_zero] at he
    let Y := first p (trim (n+1) B)
    refine ⟨X + Y,hX.add (((h.sub hX.tot).trimmed _).first),fun x => ?_,?_⟩
    · change X x [] + 0 = 0; rw [hx,zero_add]
    have hy : d Y = trim (n+1) B := d_first _ he (by intro x; simp [trim_apply,crop])
    rw [map_add,← sub_sub]
    change trim (n+1) (B - T Y) = 0
    rw [map_sub,T_def,map_add,hy,trim_sign,trim_v,show trim n Y = 0 from
      first_trim _ _ _ (by omega) _,map_zero,map_zero,add_zero]
    have hh : trim (n+1) (trim (n+1) B) = trim (n+1) B := by
      funext x y; simp only [trim_apply,crop]; split <;> simp
    rw [hh,sub_self]

lemma total_last (h : Diagonal p ρ F) (ht : T F = 0) (hz : ∀ x, F x [] = 0)
    (n : ℕ) : Bound (MonoidHom.id G) ρ n (crop (n+1) (F [])) := by
  obtain ⟨X,hX,hx,hv⟩ := alone h ht hz (n+1)
  refine ⟨trim n X [],⟨pure_crop _ _,fun a l => congrFun ((hX.trimmed n).val a []) l,?_⟩,?_⟩
  · simp [trim_apply,crop,hx]
  change d _ = _
  rw [map_sub,sub_eq_zero] at hv
  change _ = trim (n+1) F []
  rw [hv,trim_apply,trim_apply,T_nil,crop_d]

end ProfiniteFibres.Ordinary.Twisted
