module

public import Proofs.Disc.Lift

/-! Spinning painted simplices and projecting to the base. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : ℕ} [NeZero s]

def moment : C(Body 2,ℝ) :=
  ⟨fun x => x.weights 1,(continuous_apply 1).comp
    (StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous⟩

lemma moment_zero : moment (StdSimplex.single 0) = 0 := by
  change (StdSimplex.single (0:Fin 2)).weights 1 = _
  simp [StdSimplex.single]

lemma moment_one : moment (StdSimplex.single 1) = 1 := by
  change (StdSimplex.single (1:Fin 2)).weights 1 = _
  simp [StdSimplex.single]

def rising (s : ℕ) (e : n ≤ 4) (v : Fin n → ZMod p) (j : Fin n → Fin 2) :
    Sing (Sphere 4) n :=
  ⟨fun x => spin (p*s) (moment (reindex j x)) (paint (allowed_odd 1 p) e v x),
    (spin_cont _).comp ((moment.continuous.comp (reindex j).continuous).prodMk
      (paint (allowed_odd 1 p) e v).continuous)⟩

def spun (s : ℕ) [NeZero s] (e : n ≤ 4) (v : Fin n → ZMod p) (j : Fin n → Fin 2) :
    Sing (Odd (p*s) 1) n :=
  post (πL (allowed_odd 1 (p*s))) (rising s e v j)

lemma spun_face (e : n+1 ≤ 4) (v : Fin (n+1) → ZMod p)
    (j : Fin (n+1) → Fin 2) (i : Fin (n+1)) :
    face i (spun s e v j) = spun s (by omega : n ≤ 4) (v ∘ i.succAbove) (j ∘ i.succAbove) := by
  rw [spun,←post_face,spun]
  apply congrArg
  ext x : 1
  have t := ContinuousMap.congr_fun (paint_map (allowed_odd 1 p) e (by omega : n ≤ 4) v
    i.succAboveOrderEmb) x
  change spin _ _ ((paint _ _ _) _) = spin _ _ ((paint _ _ _) _)
  exact congrArg₂ (spin (p*s)) (congrArg moment (StdSimplex.map_comp x i.succAbove j).symm) t

lemma spun_shift (e : n ≤ 4) (a : ZMod p) (v : Fin n → ZMod p) (j : Fin n → Fin 2) :
    spun s e (fun i => a + v i) j = spun s e v j := by
  apply ContinuousMap.ext
  intro x
  change πL _ (spin _ _ (paint _ _ _ _)) = πL _ (spin _ _ (paint _ _ _ _))
  rw [paint_stepShift]
  exact eq_fiber.mpr ⟨injectLabel s a,(spin_label _ _ _).symm⟩

lemma spun_ends (e : n ≤ 4) (v : Fin n → ZMod p) :
    spun s e v (fun _ => 1) = spun s e v (fun _ => 0) := by
  apply ContinuousMap.ext
  intro x
  change πL _ (spin _ (moment (StdSimplex.map _ x)) (paint _ _ _ _)) =
    πL _ (spin _ (moment (StdSimplex.map _ x)) (paint _ _ _ _))
  rw [StdSimplex.map_const,StdSimplex.map_const,moment_one,moment_zero,spin_one,
    spin_zero,πL_deck]

lemma spun_base (e : n ≤ 4) (v : Fin n → ZMod p) (j : Fin n → Fin 2) :
    post (projectBase _) (spun s e v j) = post hopf (paint (allowed_odd 1 p) e v) := by
  apply ContinuousMap.ext
  intro x
  exact hopf_rot (u:=ray (p*s) (2*moment (reindex j x))) rfl (ray_norm _ _)

end CyclicBar.Geo
