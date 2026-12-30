module

public import Proofs.RegistersCode

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Acceptor
open Multiplicative Track MulAut
variable {E : ℕ → ℕ → Prop} (d : Acceptor E) {G H : Type} [Group G] [Group H]

open Gate SemidirectProduct
abbrev Perms := Gate.Sym (World d.B)
def realize (z u : d.Perms) (t : d.ι → d.Perms) : d.Data d.Perms :=
  ⟨Gate.act.comp inr,act (inl (q 0)),act (inl (l _ 0)),act (inl (r _ 0)),z,u,t⟩

namespace realize
variable {d} (z u : d.Perms) (t : d.ι → d.Perms)

lemma slide (v : Multiplicative (Ax d.B)) (w : W d.B) :
    conj ((d.realize z u t).S v) (act (inl w : World d.B)) = act (inl (moves d.B v w) : World d.B) := by
  rw [realize,MonoidHom.comp_apply,MulAut.conj_apply,inl_aut,map_mul,map_mul,map_inv,map_inv]

lemma address (x : d.B) :
    (d.realize z u t).addr x = act (inl (q x) : World d.B) := by
  change conj ((d.realize z u t).S _) (act (inl (q 0) : World d.B)) = _
  rw [slide z u t,slide_q]
  simp

lemma xy_l (i j : ℤ) :
    conj ((d.realize z u t).drive (ofAdd (i,j))) (d.realize z u t).L =
      act (inl (l d.B i) : World d.B) := by
  change conj ((d.realize z u t).S (forward d.input (AddMonoidHom.id _) (ofAdd (i,j))))
    (act (inl (l d.B 0) : World d.B)) = _
  rw [slide z u t,slide_l]
  simp [forward]

lemma xy_r (i j : ℤ) :
    conj ((d.realize z u t).drive (ofAdd (i,j))) (d.realize z u t).R =
      act (inl (r d.B j) : World d.B) := by
  change conj ((d.realize z u t).S (forward d.input (AddMonoidHom.id _) (ofAdd (i,j))))
    (act (inl (r d.B 0) : World d.B)) = _
  rw [slide z u t,slide_r]
  simp [forward]

lemma l_comm (v : Multiplicative ℤ) :
    conj (d.realize z u t).L ((d.realize z u t).Y v) = (d.realize z u t).Y v :=
  Data.comm_conj.mpr (Data.comm_conj.mp (xy_l z u t 0 v.toAdd)).symm

lemma r_comm (v : Multiplicative ℤ) :
    conj (d.realize z u t).R ((d.realize z u t).X v) = (d.realize z u t).X v :=
  Data.comm_conj.mpr (Data.comm_conj.mp (xy_r z u t v.toAdd 0)).symm

lemma m_comm (v : ℤ × ℤ) :
    conj (d.realize z u t).m ((d.realize z u t).S (ofAdd (0,v))) = (d.realize z u t).S (ofAdd (0,v)) := by
  apply Data.comm_conj.mpr
  symm
  apply Data.comm_conj.mp
  change conj ((d.realize z u t).S _) (act (inl (q 0) : World d.B)) = _
  rw [slide z u t,slide_q]
  change act (inl (q (0+0)) : World d.B) = act (inl (q 0) : World d.B)
  rw [zero_add]

lemma separates (χ : ℤ → Bool) (hz : z = test (barrier d.label χ))
    (h : (d.realize z u t).Laws) (e : Equivalence E) (i j : ℕ)
    (he : (d.realize z u t).code i = (d.realize z u t).code j) :
    χ (2^i) = χ (2^j) := by
  rw [Data.transport _ h j j (e.refl j),Data.code,Data.pow_X,Data.eq_iff] at he
  change z * (conj ((d.realize z u t).drive (ofAdd (2^i,0))) (d.realize z u t).L *
    (conj ((d.realize z u t).drive (ofAdd (0,2^j))) (d.realize z u t).R)⁻¹) = _ at he
  rw [xy_l,xy_r] at he
  let a := d.realize z u t
  change z * _ = (conj (a.drive (ofAdd (2^i,0))) a.L *
    (conj (a.drive (ofAdd (0,2^j))) a.R)⁻¹) * z at he
  unfold a at he
  rw [xy_l,xy_r,← map_inv,← map_mul,← map_inv,← map_mul,hz,central,barrier_iff] at he
  exact (paint_delta d.label χ (2^i,2^j)).mp he.2

end realize

end Acceptor

end ProfiniteFibres.Machine
