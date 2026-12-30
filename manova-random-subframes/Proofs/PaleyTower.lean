module

public import Proofs.PaleyCompression
public import Proofs.PaleyFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Paley
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {s t x y ρ a δ R : ℝ} {z : ℂ}

def orderAt (l : ℕ) := 42*2^l
def rankAt (l : ℕ) := 21*2^l

theorem order_eq (l : ℕ) : orderAt l = rankAt l+rankAt l := by
  unfold orderAt rankAt;ring

theorem order_large (l : ℕ) : 1 < orderAt l := by
  have hh : 0 < 2^l := by positivity
  unfold orderAt;omega

structure QData (l : ℕ) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  size : Fintype.card I=orderAt l
  M : Mat I
  base : Conference M
  U : ℝ → Mat I
  cont : Continuous U
  unit : ∀ s ∈ Set.Icc (0:ℝ) 1, U s * (U s)ᴴ=1
  moved : ∀ s ∈ Set.Icc (0:ℝ) 1, Conference (U s*M*(U s)ᴴ)
  det : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, 0 ≤ x →
    transformed (U s*M*(U s)ᴴ) x = D s x

attribute [instance] QData.fi QData.di

def seed : QData 0 where
  I:=J
  size:=order
  M:=H
  base:=H_good
  U:=fun s => turn (curve s)
  cont:=by have hc := curve_cont;unfold turn;fun_prop
  unit:=fun _ hs => turn_unit (curve_unit hs)
  moved:=fun _ hs => conference (curve_unit hs)
  det:=fun _ hs _ hx => base_expression hs hx

def QData.next {l : ℕ} (q : QData l) : QData (l+1) where
  I:=q.I ⊕ q.I
  size:=by rw [Fintype.card_sum,q.size,orderAt,orderAt,pow_succ];ring
  M:=double q.M
  base:=q.base.doubled
  U:=fun s => twin (q.U s)
  cont:=twin_cont q.cont
  unit:=fun _ hs => twin_unit (q.unit _ hs)
  moved:=by
    intro s hs
    rw [twin_rotate (q.unit _ hs)]
    exact (q.moved _ hs).doubled
  det:=by
    intro s hs x hx
    rw [twin_rotate (q.unit _ hs),(q.moved _ hs).transform_double]
    exact q.det _ hs _ hx

def levels : (l : ℕ) → QData l
  | 0 => seed
  | l+1 => (levels l).next

structure Sample (l : ℕ) where
  I : Type
  K : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [fk : Fintype K]
  [dk : DecidableEq K]
  F : ℝ → Matrix K I ℂ
  cols : Fintype.card I=orderAt l
  rows : Fintype.card K=rankAt l
  cont : Continuous F
  etf : ∀ s ∈ Set.Icc (0:ℝ) 1, Bias.ETF (1/2) (F s)

attribute [instance] Sample.fi Sample.di Sample.fk Sample.dk

def Sample.Q {l : ℕ} (u : Sample l) (s : ℝ) :=
  Bias.phase (1/2) (gram (1/2) (u.F s))

def supplied {l : ℕ} (u : Sample l) :=
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, 0 ≤ x → transformed (u.Q s) x = D s x


end Paley

end ManovaMoments
