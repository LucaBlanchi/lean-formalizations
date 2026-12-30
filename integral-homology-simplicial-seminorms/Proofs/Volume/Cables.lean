module
public import Proofs.Signal
public import Proofs.WordPresentation
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Words Primrec Obstruction FreeGroup
open scoped commutatorElement

abbrev W := RawWord Bool

def repeatW (w : W) : ℕ → W := Nat.rec [] fun _ v => v ++ w
lemma repeatW_pr : Primrec₂ repeatW :=
  nat_rec (g:=fun (w : W) (p : ℕ × W) => p.2 ++ w) (const []) (Primrec₂.mk (list_append.comp (snd.comp snd) fst))
lemma read_pow (w : W) (n : ℕ) : mk (repeatW w n) = mk w ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    change mk (repeatW w n ++ w) = _
    rw [← mul_mk,ih,pow_succ]

def turn (w : W) (n : ℕ) : W :=
  let u := repeatW [(true,true)] n
  u ++ w ++ invRev u

lemma turn_pr : Primrec₂ turn :=
  let h := repeatW_pr.comp (const [(true,true)] : Primrec (fun _ : W × ℕ => [(true,true)])) snd
  Primrec₂.mk (list_append.comp (list_append.comp h fst) (inverse_pr.comp h))

lemma turn_eval (w : W) (n : ℕ) : mk (turn w n) = relocate (mk w) n := by
  unfold turn
  rw [← mul_mk,← mul_mk,← inv_mk,read_pow,relocate,zpow_natCast]
  rfl

def bundleW (w : W) : ℕ → W := Nat.rec [] fun j v => v ++ turn w j
lemma bundleW_pr : Primrec₂ bundleW :=
  nat_rec (g:=fun (w : W) (p : ℕ × W) => p.2 ++ turn w p.1) (const []) (Primrec₂.mk (list_append.comp (snd.comp snd) (turn_pr.comp fst (fst.comp snd))))

lemma bundle_eval (w : W) (n : ℕ) : mk (bundleW w n) = transmit (mk w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mk (bundleW w n ++ turn w n) = _
    rw [← mul_mk,ih,turn_eval,transmit]

def commW (w v : W) := w ++ v ++ invRev w ++ invRev v
lemma commW_pr : Primrec₂ commW := Primrec₂.mk
  (list_append.comp (list_append.comp (list_append.comp fst snd)
    (inverse_pr.comp fst)) (inverse_pr.comp snd))

lemma commW_eval (w v : W) : mk (commW w v) = ⁅mk w,mk v⁆ := by
  simp only [commW,← mul_mk,← inv_mk,commutatorElement_def]

def cable (n : ℕ) : W :=
  let p := [(false,true)]
  bundleW (commW p (turn p (5^n))) (5^(n+1))

lemma cable_pr : Primrec cable := by
  have p := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact bundleW_pr.comp (commW_pr.comp (const _) (turn_pr.comp (const _)
    (p.comp (const 5) Primrec.id))) (p.comp (const 5) (nat_add.comp Primrec.id (const 1)))

lemma cable_eval (n : ℕ) : mk (cable n) = word n := by
  rw [cable,bundle_eval,commW_eval,turn_eval,word]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Int.toNat_pow_of_nonneg (by decide : (0:ℤ) ≤ 5)]
  rfl

def slot (j i : ℕ) := cable (Nat.pair i j)
lemma slot_pr (j : ℕ) : Primrec (slot j) := cable_pr.comp (Primrec₂.natPair.comp Primrec.id (const j))

end ZeroSeminorm.Vol
