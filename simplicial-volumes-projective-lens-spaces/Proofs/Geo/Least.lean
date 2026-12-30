module

public import Proofs.Geo.Put

/-! Exact weightless minima on the singular complex. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def LeastBasis {D : Type} [Preorder D] (f : Sc A X n → D) (t : D) : Prop :=
  (∃ z, Basis Set.univ z ∧ f z = t) ∧ ∀ z, Basis Set.univ z → t ≤ f z

def Weightless (A X : Type) [CommRing A] [TopologicalSpace X] (n t : ℕ) : Prop :=
  LeastBasis (fun z : Sc A X (n+1) => z.support.card) t

lemma Basis.replace {z w : Sc A X n} (hz : Basis Set.univ z)
    (hw : Cycle w) (e : Fills Set.univ (w-z)) : Basis Set.univ w := by
  refine ⟨inside_univ _,hw,?_,?_⟩
  · intro x hx cx
    obtain ⟨a,p⟩ := hz.2.2.1 x hx cx
    exact ⟨a,by simpa only [smul_sub,sub_sub_sub_cancel_right] using p.sub (e.smul a)⟩
  intro a ha
  apply hz.2.2.2 a
  simpa only [smul_sub,sub_sub_cancel] using ha.sub (e.smul a)

lemma Basis.units {z w : Sc A X n} (hz : Basis Set.univ z)
    (hw : Basis Set.univ w) : ∃ a : A, IsUnit a ∧ Fills Set.univ (w-a • z) := by
  obtain ⟨a,e⟩ := hz.2.2.1 _ hw.1 hw.2.1
  obtain ⟨b,t⟩ := hw.2.2.1 _ hz.1 hz.2.1
  refine ⟨a,IsUnit.of_mul_eq_one b ?_,e⟩
  have p := e.add (t.smul a)
  rw [smul_sub,smul_smul,sub_add_sub_cancel] at p
  apply Eq.symm
  apply sub_eq_zero.mp
  apply hw.2.2.2
  simpa [sub_smul] using p

lemma pair_fundamental {f : Word (ZMod r) → F} (hf : Coclosed n f)
    {w z : Sc F (Lens h) (n+1)} (hw : Cycle w) (v : pair h n f w = 1)
    (hz : Basis Set.univ z) : pair h n f z = 1 ∧ Basis Set.univ w := by
  obtain ⟨a,e⟩ := hz.2.2.1 w (inside_univ _) hw
  have p := annihilate hf e
  rw [map_sub,map_smul,smul_eq_mul,v] at p
  have ha := (by decide : ∀ a b : F, 1-a*b=0 → a=1 ∧ b=1) _ _ p
  refine ⟨ha.2,hz.replace hw ?_⟩
  rwa [ha.1,one_smul] at e

lemma geometric_min {f : Word (ZMod r) → F} (q : n+2 ≤ N)
    (hf : Coclosed (n+1) f) (p : Minimum (n+1) f k)
    {z : Sc F (Lens h) (n+2)} (hz : Basis Set.univ z) :
    Weightless F (Lens h) (n+1) k ∧ pair h (n+1) f z = 1 := by
  obtain ⟨⟨b,u,d,v,t⟩,l⟩ := p
  have c := place_cycle h q u d
  have e := (place_eval h q f u).trans v
  have r₁ (x : Sc F (Lens h) (n+2)) (hx : Basis Set.univ x) :=
    pair_fundamental hf (w:=place h q b) c e hx
  have r₂ (x : Sc F (Lens h) (n+2)) (hx : Basis Set.univ x) : k ≤ x.support.card := by
    have m := l _ (words_uniform x) (words_cycle hx.2.1) ((words_eval f x).trans (r₁ x hx).1)
    simpa [words] using m
  have w := (r₁ z hz).2
  exact ⟨⟨⟨_,w,le_antisymm ((place_size h q b).trans_eq t) (r₂ _ w)⟩,r₂⟩,(r₁ z hz).1⟩

end CyclicBar.Geo
