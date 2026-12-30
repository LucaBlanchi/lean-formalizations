module

public import Proofs.Remove
public import Proofs.Trimming

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {G D M : Type} [AddCommGroup M] {F H : Mix D G M} {n : ℕ}

lemma trim_twice (n k : ℕ) (F : Mix D G M) :
    trim k (trim n F) = if k=n then trim n F else 0 := by
  funext x y
  by_cases hk : k=n
  · subst k; rw [ite_eq_left rfl]; simp only [trim_apply,crop]; split <;> simp
  simp only [ite_eq_right hk,trim_apply,crop,Pi.zero_apply]
  split_ifs <;> first | rfl | omega

lemma subtract_top (h : VBound (n+2) F) {Z Y : Mix D G M}
    (hv : v Z = 0) (he : trim (n+1) F = d Z + v Y) :
    VBound (n+1) (F - T (trim (n+1) Z + sgn (trim n Y))) := by
  intro k hk
  have vz : v (trim (n+1) Z) = 0 := by rw [← trim_v,hv,map_zero]
  have ee : d (trim (n+1) Z) + v (trim n Y) = trim (n+1) F := by
    have e := trim_twice (n+1) (n+1) F
    rw [← trim_d,← trim_v,← map_add,← he,e,ite_eq_left rfl]
  rw [map_sub,map_add,T_def,T_def,vz,map_zero,add_zero,sgn_v,sgn_sgn,
    add_left_comm (d (trim _ Z)),map_add,trim_d,trim_sign,trim_twice,ite_eq_right (show k ≠ n by omega),
    map_zero,map_zero,zero_add,ee,trim_twice]
  split_ifs with heq
  · subst k; rw [sub_self]
  rw [h _ (by omega),sub_zero]


variable [Group G] [Group D] {p : G →* D} (s : Scaler p M)
include s in
lemma total_first (n : ℕ) (h : VBound (n+1) F) (ht : T F = 0)
    (hi : Equi p F) (hz : F [] = 0) : ∃ X, Equi p X ∧ X [] = 0 ∧ T X = F := by
  induction n generalizing F with
  | zero => exact ⟨0,Equi.zero,rfl,by rw [h.vanish ht,map_zero]⟩
  | succ n ih =>
    obtain ⟨Z,Y,hZ,z0,hv,hY,y0,he⟩ :=
      s.eliminate (h.column ht hi hz) (hi.trimmed n).sign.neg (VBound.edge n ht)
    let L := trim (n+1) Z + sgn (trim n Y)
    have hL : Equi p L := (hZ.trimmed _).add (hY.trimmed _).sign
    have e : L [] = 0 := by simp [L,sgn_app,trim_nil _ z0,trim_nil _ y0]
    unfold L at e
    obtain ⟨X,hX,x0,hx⟩ := ih (subtract_top h hv he) (by rw [map_sub,ht,TT,sub_zero])
      (hi.sub hL.tot) (by rw [Pi.sub_apply,hz,T_nil,e,map_zero,sub_zero])
    exact ⟨X+L,hX.add hL,by rw [Pi.add_apply,x0,zero_add]; exact e,by rw [map_add,hx,sub_add_cancel]⟩

end ProfiniteFibres.Ordinary
