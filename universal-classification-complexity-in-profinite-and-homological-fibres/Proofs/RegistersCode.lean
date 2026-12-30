module

public import Proofs.RegistersLaw

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Acceptor
open Multiplicative Track MulAut
variable {E : ℕ → ℕ → Prop} (d : Acceptor E) {G H : Type} [Group G] [Group H]

namespace Data
variable {d} (a : d.Data G)

lemma eq_iff (z L R : G) :
    conj L⁻¹ z = conj R⁻¹ z ↔ z * (L*R⁻¹) = L*R⁻¹ * z := by
  rw [← comm_conj,← (conj L).injective.eq_iff,← MulAut.mul_apply,← MulAut.mul_apply,
    ← map_mul,← map_mul,mul_inv_cancel,map_one,one_apply]
  rw [eq_comm (a := z),comm_conj,comm_conj,eq_comm]

lemma drive_q (h : a.Laws) (v : ℤ × ℤ) :
    conj (a.drive (ofAdd v)) (a.addr d.input.off) = a.addr (d.input v) := by
  have hm := (comm_conj.mp (h.2.2.2.2.2.2.1 v)).symm
  have e : a.drive (ofAdd v) = a.S (ofAdd (d.input.lin v,0)) * a.S (ofAdd (0,v)) := by
    rw [← map_mul]
    change a.S (ofAdd (d.input.lin v,v)) = a.S (ofAdd ((d.input.lin v,0)+(0,v)))
    simp
  have he : conj (a.S (ofAdd (0,v))) (a.addr d.input.off) = a.addr d.input.off := by
    rw [addr,conj_conj,comm_conj.mpr hm]
    have eq := (Commute.all (ofAdd (0,v)) (ofAdd (d.input.off,0))).map a.S
    rw [comm_conj.mpr eq]
  rw [e,map_mul,MulAut.mul_apply,he,a.shift]

lemma xy (i j : ℤ) : a.drive (ofAdd (i,j)) = a.X (ofAdd i) * a.Y (ofAdd j) := by
  change _ = a.drive (ofAdd (i,0)) * a.drive (ofAdd (0,j))
  rw [← map_mul]
  change _ = a.drive (ofAdd ((i,0)+(0,j)))
  simp

lemma xy' (i j : ℤ) : a.drive (ofAdd (i,j)) = a.Y (ofAdd j) * a.X (ofAdd i) := by
  rw [a.xy]
  exact (Commute.all (ofAdd (i,0)) (ofAdd (0,j))).map a.drive

lemma input_law (h : a.Laws) (i j : ℤ) :
    conj a.u (a.addr (d.input (i,j))) = a.addr (d.input (i,j)) *
      (conj (a.X (ofAdd i)) a.L * (conj (a.Y (ofAdd j)) a.R)⁻¹) := by
  have hx : conj (a.drive (ofAdd (i,j))) a.L = conj (a.X (ofAdd i)) a.L := by
    rw [a.xy,map_mul,MulAut.mul_apply,
      comm_conj.mpr (comm_conj.mp (h.2.2.2.2.1 _)).symm]
  have hy : conj (a.drive (ofAdd (i,j))) a.R = conj (a.Y (ofAdd j)) a.R := by
    rw [a.xy',map_mul,MulAut.mul_apply,
      comm_conj.mpr (comm_conj.mp (h.2.2.2.2.2.1 _)).symm]
  rw [← a.drive_q h,conj_conj,h.2.2.2.1,h.2.2.1,map_mul,map_mul,map_inv,hx,hy]

lemma pow_X (i : ℕ) : (a.X (ofAdd 1))^(2^i : ℕ) = a.X (ofAdd (2^i : ℤ)) := by
  rw [← map_pow]
  apply congrArg
  apply toAdd.injective
  change (2^i : ℕ) • (1:ℤ) = 2^i
  simp

lemma transport (h : a.Laws) (i j : ℕ) (e : E i j) :
    a.code i = conj (conj (a.Y (ofAdd (2^j : ℤ))) a.R)⁻¹ a.z := by
  have hm := a.connected h i j e
  have he := (move_iff _ _ _ h.2.1).mp hm
  rw [a.input_law h] at he
  rw [code,a.pow_X,eq_iff]
  apply mul_left_cancel (a := a.addr (d.input (2^i,2^j)))
  rw [← mul_assoc,← hm,mul_assoc,he,mul_assoc]

lemma equal (h : a.Laws) (e : Equivalence E) (i j : ℕ) (he : E i j) :
    a.code i = a.code j :=
  (a.transport h i j he).trans (a.transport h j j (e.refl j)).symm

end Data

end Acceptor

end ProfiniteFibres.Machine
