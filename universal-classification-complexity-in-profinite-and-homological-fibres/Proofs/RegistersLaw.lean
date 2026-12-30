module

public import Proofs.Barrier
public import Proofs.Acceptor
public import Mathlib.Tactic.Group

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Acceptor
open Multiplicative Track MulAut
variable {E : ℕ → ℕ → Prop} (d : Acceptor E) {G H : Type} [Group G] [Group H]

/-- A tuple in a target group, with translations and finitely many distinguished elements. -/
structure Data (G : Type) [Group G] where
  S : Multiplicative (Ax d.B) →* G
  m : G
  L : G
  R : G
  z : G
  u : G
  t : d.ι → G

namespace Data
variable {d} (a : d.Data G)

def map (f : G →* H) : d.Data H :=
  ⟨f.comp a.S,f a.m,f a.L,f a.R,f a.z,f a.u,f ∘ a.t⟩

def addr (b : d.B) : G := conj (a.S (ofAdd (b,0))) a.m

def drive : Multiplicative (ℤ × ℤ) →* G :=
  a.S.comp (forward d.input (AddMonoidHom.id _))

def wire (i : d.ι) (f : Port (d.w i).R d.B) :=
  a.S.comp (forward f 0)

def X : Multiplicative ℤ →* G := a.drive.comp (AddMonoidHom.toMultiplicative (.inl _ _))
def Y : Multiplicative ℤ →* G := a.drive.comp (AddMonoidHom.toMultiplicative (.inr _ _))

def Laws :=
  a.z * a.addr d.seed = a.addr d.seed * a.z ∧
  a.z * a.u = a.u * a.z ∧
  conj a.u (a.addr d.input.off) = a.addr d.input.off * (a.L * a.R⁻¹) ∧
  (∀ v, conj a.u (a.drive v) = a.drive v) ∧
  (∀ v, conj a.L (a.Y v) = a.Y v) ∧
  (∀ v, conj a.R (a.X v) = a.X v) ∧
  (∀ v, conj a.m (a.S (ofAdd (0,v))) = a.S (ofAdd (0,v))) ∧
  ∀ i, a.z * a.t i = a.t i * a.z ∧
    conj (a.t i) (a.addr (d.w i).l.off) = a.addr (d.w i).r.off ∧
    ∀ x, conj (a.t i) (a.wire i (d.w i).l x) = a.wire i (d.w i).r x

def code (i : ℕ) := conj (conj ((a.X (ofAdd 1))^(2^i : ℕ)) a.L)⁻¹ a.z

lemma map_code (f : G →* H) (i : ℕ) : (a.map f).code i = f (a.code i) := by
  simp only [code,MulAut.conj_apply]
  simp [Data.map,X,drive]

lemma shift (b c : d.B) : conj (a.S (ofAdd (b,0))) (a.addr c) = a.addr (b+c) := by
  rw [addr,addr,← MulAut.mul_apply,← map_mul,← map_mul]
  congr 2

lemma wire_addr (i : d.ι) (f : Port (d.w i).R d.B) (x : (d.w i).R) :
    a.addr (f x) = conj (a.wire i f (ofAdd x)) (a.addr f.off) :=
  (a.shift (f.lin x) _).symm

lemma conj_conj (x y z : G) : conj x (conj y z) = conj (conj x y) (conj x z) := by
  simp only [conj_apply]
  group

lemma comm_conj {x y : G} : conj x y = y ↔ x*y = y*x := by
  rw [conj_apply,mul_inv_eq_iff_eq_mul]

lemma move_iff (z t x : G) (ht : z*t = t*z) :
    z*x = x*z ↔ z * conj t x = conj t x * z := by
  have he : conj t z = z := comm_conj.mpr ht.symm
  exact (conj t).injective.eq_iff.symm.trans (by rw [map_mul,map_mul,he])

lemma connected (h : a.Laws) (i j : ℕ) (e : E i j) :
    a.z * a.addr (d.input (2^i,2^j)) = a.addr (d.input (2^i,2^j)) * a.z := by
  apply d.path (fun b => a.z * a.addr b = a.addr b * a.z) _ h.1 i j e
  intro k x
  obtain ⟨hz,hm,hw⟩ := h.2.2.2.2.2.2.2 k
  have eq : conj (a.t k) (a.addr ((d.w k).l x)) = a.addr ((d.w k).r x) := by
    rw [a.wire_addr k,a.wire_addr k,conj_conj,hw,hm]
  exact (move_iff _ _ _ hz).trans (by rw [eq])

end Data

end Acceptor

end ProfiniteFibres.Machine
