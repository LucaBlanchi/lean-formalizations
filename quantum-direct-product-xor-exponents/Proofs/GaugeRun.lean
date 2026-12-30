module

public import Proofs.GaugeCalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous deformation of a transition circuit. The same enlarged
state works for every tested port and every admissible local gauge. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X A I J : Type} [Fintype X] [Fintype I] [Fintype J] {k t : ℕ}

def linRead (b : Vec I) (u : I → Triple X) : Triple X := ∑ i,b i • u i

omit [Fintype X] in
theorem measure (b : Vec I) (u : I → Triple X) (p : Vec Port) (G : End X) (x : X) :
    G (readPort p (linRead b u)) x = dot b (fun i => G (readPort p (u i)) x) := by
  have he : readPort p (linRead b u) = ∑ i,b i • readPort p (u i) := by
    ext x
    simp only [readPort,linRead,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,map_sum];simp [dot,Finset.sum_apply]

theorem test_read {b : Vec I} (hb : dot b b=1) (u : I → Triple X)
    (P : J → Vec Port) (G : End X) :
    test P G (linRead b u) ≤ ∑ i,test P G (u i) := by
  unfold test
  conv => rhs;rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  unfold norm2 dot
  conv => rhs;rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [measure,←sq]
  exact (dot_bound b _).trans (by rw [hb,one_mul];exact le_rfl)

def free (B : Gate I) (u : I → Triple X) (i : I) : Triple X :=
  linRead (fun l => B.act (basisVec l) i) u

omit [Fintype X] in
theorem free_eq (B : Gate I) (u : I → Triple X) (i : I) (j : Port) (x : X) :
    free B u i j x = B.act (fun l => u l j x) i := by
  rw [expand_row]
  simp [free,linRead,Finset.sum_apply,mul_comm]

theorem test_free (B : Gate I) (u : I → Triple X) (P : J → Vec Port) (G : End X) :
    ∑ i,test P G (free B u i) = ∑ i,test P G (u i) := by
  unfold test
  rw [sum_comm, sum_comm (f:=fun i j => norm2 (G (readPort (P j) (u i))))]
  refine sum_congr rfl fun j _ => ?_
  unfold norm2 dot
  conv => lhs;rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let v (i) := G (readPort (P j) (u i)) x
  have he (i) : G (readPort (P j) (free B u i)) x = B.act v i := by
    rw [free,measure,expand_row]
    simp [dot,v,mul_comm]
  simp only [he]
  exact B.preserve v v

def origin (a : ℝ) : Triple X := fun j => if j=0 then a • (1:Vec X) else 0

def source (P : J → Vec Port) (G : End X) := (∑ j,(P j 0)^2)*norm2 (G 1)

theorem origin_test (P : J → Vec Port) (G : End X) (a : ℝ) :
    test P G (origin a) = (a*a)*source P G := by
  have he (p : Vec Port) : readPort p (origin (X:=X) a) = p 0 • (a • (1:Vec X)) := by
    simp [readPort,origin,smul_ite]
  simp only [test,he,map_smul,norm2_scale,source,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {enc : X → Cube A} {F : Vec X} {D : ℝ}
namespace Witness
variable (W : Witness enc F D) (a e : ℝ)

def routed : Option (Fin k × A) → Action (Word X k)
  | none => LinearMap.id
  | some (l,i) => site (W.call a e i) l

theorem route_zero (p : Option (Fin k × A)) (u : Triple (Word X k)) (x : Word X k) :
    W.routed a e p u 0 x = phase (input enc x) p * u 0 x := by
  cases p with
  | none => simp [routed,phase]
  | some p => exact site_phase (W.call_zero a e p.2) p.1 u x

theorem route_contract {P : J → Vec Port} {G : End X} {r : ℝ}
    (hr : 1 ≤ r) (h : ∀ i,contract P G r (W.call a e i)) (p : Option (Fin k × A)) :
    contract P (tensor G k) r (W.routed a e p) := by
  cases p with
  | none =>
    intro u
    exact le_mul_of_one_le_left (sum_nonneg fun _ _ => dot_nonneg _) hr
  | some p => exact (h p.2).site p.1

theorem simulate {v : Cube (Fin k × A) → Vec I} (h : Pure (Fin k × A) I t v) :
    ∃ u : I → Triple (Word X k),(∀ i x,u i 0 x = v (input enc x) i) ∧
      ∀ (J : Type) [Fintype J] (P : J → Vec Port) (G : End X) (r : ℝ),1 ≤ r →
        (∀ i,contract P G r (W.call a e i)) →
        (∑ i,test P (tensor G k) (u i)) ≤ r^t * source P (tensor G k) := by
  induction h with
  | start v hv =>
    refine ⟨fun i => origin (v i),fun i x => by simp [origin],?_⟩
    intro J _ P G r _ _
    simp only [origin_test,←sum_mul,pow_zero,one_mul]
    rw [show ∑ i,v i*v i = 1 from hv,one_mul]
  | free _ B ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨free B u,fun i x => ?_,?_⟩
    · simp [free_eq,hu]
    intro J inst P G r hr hc
    rw [test_free]
    exact he J P G r hr hc
  | query _ p ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨fun i => W.routed a e (p i) (u i),fun i x => by simp only [route_zero,hu],?_⟩
    intro J inst P G r hr hc
    have hh := sum_le_sum (s:=univ) (fun i _ => W.route_contract a e hr hc (p i) (u i))
    rw [←mul_sum] at hh
    rw [pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left (he J P G r hr hc) (by linarith))

theorem amplitude {f : Word X k → ℝ} (h : Transition enc k t f) :
    ∃ u : Triple (Word X k),u 0 = f ∧
      ∀ (J : Type) [Fintype J] (P : J → Vec Port) (G : End X) (r : ℝ),1 ≤ r →
        (∀ i,contract P G r (W.call a e i)) →
        test P (tensor G k) u ≤ r^t * source P (tensor G k) := by
  obtain ⟨I,_,v,b,hv,hb,he⟩ := h
  obtain ⟨u,hu,hs⟩ := W.simulate a e hv
  refine ⟨linRead b u,?_,?_⟩
  · ext x;rw [he];simp [dot,linRead,Finset.sum_apply,hu]
  intro J inst P G r hr hc
  exact (test_read hb _ _ _).trans (hs J P G r hr hc)

end Witness
end DirectProduct.Bend
