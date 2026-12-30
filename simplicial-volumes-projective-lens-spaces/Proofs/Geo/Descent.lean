module

public import Proofs.Geo.Periodic

/-! Recovering an arbitrary lifted cycle by descending the periodic resolution. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {s : Bool} {v : Sc A (Sphere N) (n+1)}

lemma empty_eq (z : Sc A X 0) : ∃ t : A, z = t • seed X := by
  refine ⟨z (empty X),?_⟩
  ext x
  rw [eq_empty x]
  simp [seed,cell]

lemma Tower.correct (t : Tower h s v) (q : ∀ i, i ≤ n → High A (Set.univ : Set (Sphere N)) i)
    (z : Sc A (Sphere N) (n+1)) (hz : n = 0 ∨ ∃ w, bd z = altern h s w) :
    ∃ (a : A) (b : Sc A (Sphere N) (n+1)), Cycle (z - a • v - altern h s b) := by
  induction t with
  | start e =>
    obtain ⟨a,ha⟩ := empty_eq (bd z)
    refine ⟨a,0,?_⟩
    change bd _ = 0
    rw [map_zero,sub_zero,map_sub,map_smul,e,ha,sub_self]
  | @step n s v w t e ih =>
    obtain ⟨y,hy⟩ := hz.resolve_left (by omega)
    have d : altern h s (bd y) = 0 := by rw [← bd_altern,←hy,bd_bd]
    have qy : n = 0 ∨ ∃ u, bd y = altern h (!s) u := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        obtain ⟨u,hu⟩ := altern_exact s d
        exact Or.inr ⟨u,hu.symm⟩
    obtain ⟨a,b,r⟩ := ih (fun i l => q i (by omega)) y qy
    obtain ⟨f,_,hf⟩ := q _ le_rfl _ (inside_univ _) r
    refine ⟨a,f,?_⟩
    change bd _ = 0
    rw [map_sub,map_sub,map_smul,hy,e,bd_altern,hf,map_sub,map_sub,map_smul,altern_sq,sub_zero,
      sub_self]

lemma push_fills (f : C(X,Y)) {z : Sc A X n} (p : Fills Set.univ z) :
    Fills Set.univ (push f z) := by
  obtain ⟨d,_,e⟩ := p
  exact ⟨_,inside_univ _,(bd_push f d).trans (congrArg (push f) e)⟩

lemma Tower.descend (t : Tower h s v) (g : Stage Set.univ (deckSum h v))
    (p : altern (A:=A) (n:=n) h s = stepDiff h)
    (p' : altern (A:=A) (n:=n+1) h s = stepDiff h)
    (hc : Cycle (push (πL h) v)) : Basis Set.univ (push (πL h) v) := by
  refine ⟨inside_univ _,hc,?_,?_⟩
  · intro z _ hz
    change bd z = 0 at hz
    obtain ⟨w,hw⟩ := stepDiff_of_push h (bd (up z)) (by rw [←bd_push,push_up,hz])
    obtain ⟨a,b,e⟩ := t.correct (fun i q => g.acyclic i (by omega)) (up z)
      (Or.inr ⟨w,by rw [p,hw]⟩)
    obtain ⟨d,y⟩ := g.basis.2.2.1 _ (inside_univ _) e
    have f := push_fills (πL h) y
    rw [p',map_sub,map_sub,map_sub,push_up,map_smul,push_stepDiff,sub_zero,map_smul,push_deckSum,
      smul_smul,sub_sub] at f
    exact ⟨a+d*(r : A),by rw [add_smul];exact f⟩
  rintro a ⟨d,_,e⟩
  apply g.basis.2.2.2
  exact ⟨transfer d,inside_univ _,by rw [←transfer_bd,e,map_smul,transfer_push]⟩

end CyclicBar.Geo
