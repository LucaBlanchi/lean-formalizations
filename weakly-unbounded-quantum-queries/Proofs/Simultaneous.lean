module

public import Proofs.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Querying all unknown free addresses in superposition. -/
@[expose] public section
noncomputable section
namespace WeakQueries.Window
open Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {r s q : ℕ} 


variable (L : Form V)

def look (a : Lab r s → V) : Fin r → V := fun i => pref (a ∘ Sum.inl) (.inl i)
def known (a : Lab r s → V) :=
  ∑ j : Fin s, L.dot (a (.inr j)) (pref (a ∘ Sum.inl) (.inr j))

def shift (r s : ℕ) :
    ((Lab r s → V) × (Fin r → V)) ≃ ((Lab r s → V) × (Fin r → V)) where
  toFun i := (i.1,i.2+look i.1)
  invFun i := (i.1,i.2-look i.1)
  left_inv := by intro i; simp
  right_inv := by intro i; simp

def shifted (r s : ℕ) : Gate ((Lab r s → V) × (Fin r → V)) where
  act :=
    { toFun := fun u => u ∘ shift r s
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  preserve u v := (shift r s).sum_comp (fun i => u i * v i)

theorem read (r s : ℕ) :
    ∃ u, Batch (Addr r s V) (Lab r s → V) (Fintype.card (Lab r s)) u ∧
      ∀ x a, L.labels addr x a → u x = unitAt a := by
  let G := L.array (Lab r s)
  let p := Form.entries (fun i y => some (addr (r:=r) (s:=s) (V:=V) i y))
  refine ⟨_,⟨G.wave 0,p,G.walsh,G.wave_norm 0,fun _ => rfl⟩,?_⟩
  intro x a hx
  have eq (z : Lab r s → V) : phase (p z) x = sign (G.dot a z) := by
    change ∏ i, address x (p z i) = sign (∑ i, L.dot (a i) (z i))
    rw [sign_sum]
    exact Fintype.prod_equiv (Fintype.equivFin (Lab r s)).symm _ _
      fun i => congrArg sign (hx _ _)
  simp only [eq]
  rw [G.modulate,add_zero,G.wave_read]

theorem overlap (a : Lab r s → V) (u : (Fin r → V) → ℝ) :
    inner ((shifted r s).act (tensor ((Gate.diagonal (known L)).act (unitAt a))
      (unitAt 0))) (tensor (unitAt a) u) = sign (known L a) * u (look a) := by
  let G := L.array (Fin r)
  change inner _ _ = _
  unfold inner
  rw [Fintype.sum_prod_type,sum_eq_single a]
  · change ∑ i, sign (known L a)*unitAt a a*unitAt 0 (i+look a) * (unitAt a a*u i) = _
    simp [unitAt,G.eq_iff]
  · intro j _ hj
    simp [tensor,unitAt,hj]
  simp

theorem simultaneous (r s : ℕ) :
    ∃ p, parallel (Addr r s V) (2*(r+s)) p ∧ ∀ x a, L.labels addr x a →
      p x = sign (fn L x)*(1/Real.sqrt (Fintype.card (Fin r → V))) := by
  obtain ⟨u,hu,eu⟩ := read L r s
  let G := L.array (Fin r)
  let path := Form.entries (fun i y => some (raw (r:=r) (s:=s) (V:=V) i y))
  let v (x : Cube (Addr r s V)) (i : Fin r → V) := phase (path i) x * G.wave 0 i
  have hv : Batch (Addr r s V) (Fin r → V) (Fintype.card (Fin r)) v :=
    ⟨_,path,Gate.id _,G.wave_norm 0,fun _ => rfl⟩
  have hz : Batch (Addr r s V) (Fin r → V) (Fintype.card (Fin r)) (fun _ => unitAt 0) :=
    ⟨_,fun _ _ => none,Gate.id _,unit_norm 0,by intro x;ext;simp [Gate.id,phase,address]⟩
  rw [show 2*(r+s) = Fintype.card (Lab r s) + Fintype.card (Fin r) by
    simp [Lab,Seq];omega]
  refine ⟨_, Mix.pure ⟨_,inferInstance,_,_,
    ((Batch.tensor (hu.free (Gate.diagonal (known L))) hz).free (shifted r s)),hu.tensor hv,rfl⟩,?_⟩
  intro x a ha
  have eq : phase (path (look a)) x = sign (∑ i, x (raw i (look a i))) := by
    rw [sign_sum,phase]
    exact Fintype.prod_equiv (Fintype.equivFin (Fin r)).symm _ _ fun _ => rfl
  rw [eu x a ha,overlap L]
  unfold v
  rw [eq,G.wave_value,Form.zero',sign_zero,answer ha,evaluate]
  simp only [ha _,sign_add,known,look]
  ring

end WeakQueries.Window
