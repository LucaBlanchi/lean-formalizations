module
public import Proofs.Pencil.Track
public import Proofs.Pencil.Orthogonal
public import Proofs.Pencil.Silent
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {b c : Net K V W} {s : ℕ} [Finite K]

def phase (g h a d : Box b) (l m : W) (t : K) :=
  if g.x = a.x ∧ h.x = d.x then psi ((g.z - a.z) l + (h.z - d.z) m + t) else 0

def hit (g h a d : Box b) : ℝ := if g = a ∧ h = d then 1 else 0

theorem inversion [Finite W] (g h a d : Box b) :
    avg (fun u : W × W => phase g h a d u.1 u.2 0) =
      hit g h a d * ((Nat.card K : ℝ) - 1) := by
  by_cases e : g = a ∧ h = d
  · obtain ⟨rfl,rfl⟩ := e
    simp [phase,hit,psi]
  rw [hit,ite_eq_right e,zero_mul]
  by_cases eq : g.x = a.x ∧ h.x = d.x
  · have hn : ¬(g.z-a.z = 0 ∧ h.z-d.z = 0) := by
      rintro ⟨f,r⟩
      exact e ⟨Box.ext eq.1 (sub_eq_zero.mp f),Box.ext eq.2 (sub_eq_zero.mp r)⟩
    simpa only [phase,eq,and_self,↓reduceIte,add_zero] using orthogonal _ _ hn
  simp [phase,eq]

def signal [Finite V] [Finite (Dual K W)] (w w' : FreeGroup (Fin s)) (a d : Box b) (l m : W) :=
  avg fun x : Fin s → Box b => phase (FreeGroup.lift x w) (FreeGroup.lift x w') a d l m 0

omit [Finite K] in
theorem shift_signal [Finite V] [Finite (Dual K W)] (w w' : FreeGroup (Fin s)) (a d : Box b)
    (l m : W) (L : V →ₗ[K] Dual K W) :
    signal w w' a d l m = avg (fun x : Fin s → Box b =>
      phase (FreeGroup.lift x w) (FreeGroup.lift x w') a d l m (L a.x l + L d.x m)) := by
  let T := LinearEquiv.refl K V
  symm
  apply avg_equiv (Equiv.piCongrRight fun _ => reindex b b T.toEquiv L)
  intro x
  let y := reindex b b T.toEquiv L ∘ x
  have hw := word_eval T L l (iso.refl (b l)) x w
  have hv := word_eval T L m (iso.refl (b m)) x w'
  change _ = phase (FreeGroup.lift y w) (FreeGroup.lift y w') a d l m 0
  unfold y phase
  simp only [hw.1,hv.1,T,LinearEquiv.refl_apply,LinearMap.sub_apply,hw.2,hv.2]
  split
  · next h => rw [h.1,h.2]; congr 1; abel
  · rfl

theorem signal_zero [Finite V] [Finite (Dual K W)] (w w' : FreeGroup (Fin s)) (a d : Box b)
    (l m : W) (hn : ¬Silent K a.x d.x l m) : signal w w' a d l m = 0 := by
  obtain ⟨f,hf⟩ := not_forall.mp hn
  obtain ⟨u,hu⟩ := Projective.exists_dual_eq_one K hf
  let g (x : Fin s → Box b) := phase (FreeGroup.lift x w) (FreeGroup.lift x w') a d l m
  apply vanish g
  · intro t
    let L := f.smulRight (t • u)
    have he : L a.x l + L d.x m = t := by
      simpa [L,mul_add,mul_assoc,mul_comm,mul_left_comm] using congrArg (t * ·) hu
    exact (shift_signal w w' a d l m L).trans (by rw [he])
  · intro x
    change avg (fun t => phase (FreeGroup.lift x w) (FreeGroup.lift x w') a d l m t) = 0
    by_cases h : (FreeGroup.lift x w).x = a.x ∧ (FreeGroup.lift x w').x = d.x <;> simp [phase,h]

end WordTests.Pencil
