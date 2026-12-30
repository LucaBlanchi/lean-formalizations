module

public import Proofs.Geo.Bend

/-! Coning twice produces an oriented arc join with prescribed endpoints. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Allowed N r}

lemma same_cone (q : 2*j+1 < N) (t : Inside (First N j) c) :
    (bent r q).cone c = (apex (by omega : 2*j < N)).cone c := by
  let l := apex (by omega : 2*j < N)
  refine t.ext (f:=(bent r q).cone) (g:=l.cone) fun x hx => ?_
  have h₁ : Within (Fan N j r) x := fun z => first_fan (hx z)
  have h₂ : Within (North N j) x := fun z => first_north (hx z)
  rw [(bent r q).cone_cell _ h₁,l.cone_cell _ h₂]
  congr 1
  apply ContinuousMap.ext
  intro u
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨⟨s,w⟩,rfl⟩ := join_surj (n+1) u
    change run ((bent r q).raise x h₁) (join s w) = run (l.raise x h₂) (join s w)
    rw [Contraction.run_raise,Contraction.run_raise]
    change clamp (endPt q) (bend r q (s,run x w)) =
      clamp (endPt q) (toward (endPt q) (s,run x w))
    simp [bend,show (x w).val j = 0 from hx w _ le_rfl]

def arc (h : Allowed N r) (q : 2*j+1 < N) :
    Sc A (Sphere N) n →ₗ[A] Sc A (Sphere N) (n+2) :=
  (bent r q).cone.comp ((shift h 1).comp (apex (by omega : 2*j < N)).cone)

lemma arc_bd (h : Allowed N r) (q : 2*j+1 < N)
    (t : Inside (First N j) c) (e : Cycle c) (inv : shift h 1 c = c) :
    bd (arc h q c) = diff h ((apex (by omega : 2*j < N)).cone c) := by
  have p := inside_shift _ (meridian_fan h) (apex_support (by omega : 2*j < N) t)
  rw [arc,LinearMap.comp_apply,LinearMap.comp_apply,(bent r q).bd_cone p,bd_shift,apex_bd _ t e,
    inv,same_cone q t,diff_eq]

lemma arc_fan (h : Allowed N r) (q : 2*j+1 < N) (t : Inside (First N j) c) :
    Inside (Fan N j r) (arc h q c) :=
  (bent r q).inside_cone (inside_shift _ (meridian_fan h) (apex_support _ t))

lemma total_first (h : Allowed N r) (q : 2*j+1 < N) (t : Inside (First N j) c) :
    Inside (First N (j+1)) (total h (arc h q c)) := by
  rw [total_eq]
  exact Carries.sum fun _ _ => inside_shift _ (turn_first h _)
    (inside_mono (arc_fan h q t) fun _ hx => hx.1)

end CyclicBar.Geo
