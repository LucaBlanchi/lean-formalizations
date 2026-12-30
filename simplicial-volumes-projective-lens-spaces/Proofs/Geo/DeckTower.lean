module

public import Proofs.Geo.Orbit

/-! Periodic resolution with sectors grouped along a subgroup. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def sector (h : Order N r) (q : 2*j+1 < N) : Sc A (Sphere N) (2*j+2) :=
  packet h (arc h.fine q (globe h.fine j))

lemma sector_bd (h : Order N r) (q : 2*j+1 < N) : bd (sector (A:=A) h q) =
    stepDiff h ((apex (by omega : 2*j < N)).cone (globe h.fine j)) :=
  packet_bd h (arc_bd h.fine q (globe_first _ _)
    (globe_stage _ (by omega)).basis.2.1 (globe_inv _ _))

lemma sector_sum (h : Order N r) (q : 2*j+1 < N) :
    deckSum h (sector (A:=A) h q) = globe h.fine (j+1) :=
  (sum_packet h _).trans (globe_succ _ q).symm

lemma cone_tower (h : Order N r) (q : 2*j < N) :
    Tower h false ((apex q).cone (globe (A:=A) h.fine j)) := by
  induction j with
  | zero =>
    exact .start (apex_bd q (globe_first h.fine _) (globe_stage h.fine q.le).basis.2.1)
  | succ j ih =>
    have p : 2*j+1 < N := by omega
    have t : Tower h true (sector (A:=A) h p) :=
      .step (s:=true) (ih (by omega)) (sector_bd h p)
    exact .step (s:=false) t ((apex_bd q (globe_first h.fine _)
      (globe_stage h.fine q.le).basis.2.1).trans (sector_sum h p).symm)

lemma arc_tower (h : Order N r) (q : 2*j+1 < N) :
    Tower h true (sector (A:=A) h q) :=
  .step (s:=true) (cone_tower h (by omega)) (sector_bd _ _)

end CyclicBar.Geo
