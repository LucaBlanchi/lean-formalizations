module

public import Proofs.Flat

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D]

def trace (r : List G) (f : C G) : C G := fun l => (r.map (fun x => pull (x*·) f l)).sum

def IsometricComparison (p : G →* D) :=
  Function.Surjective p ∧
  (∀ f : C G, diff (diff f) = 0) ∧
  (∀ f, pull p (diff f) = diff (pull p f)) ∧
  (∀ n f g, pull p (cup n f g) = cup n (pull p f) (pull p g)) ∧
  (∀ r f, trace r (pull p f) = pull p (trace (r.map p) f)) ∧
  (∀ f n c, HasBound (pull p f) n c ↔ HasBound f n c) ∧
  (∀ (U : Subgroup D) f, Invariant (U.comap p) (pull p f) ↔ Invariant U f) ∧
  ∃ down : C G → C D, ∃ K : C G → C G,
    (∀ f, down (pull p f) = f) ∧
    (∀ f n c, HasBound f n c → HasBound (down f) n c) ∧
    (∀ f n c, HasBound f (n+1) c → HasBound (K f) n (n*c)) ∧
    (∀ f, K f [] = 0) ∧
    (∀ (U : Subgroup D) f, Good f → Invariant (U.comap p) f → Invariant U (down f)) ∧
    (∀ U f, Invariant U f → Invariant U (K f)) ∧
    (∀ f g, Good f → Good g → down (f-g) = down f - down g) ∧
    (∀ f g, Good f → Good g → K (f-g) = K f - K g) ∧
    (∀ f, Good f → down (diff f) = diff (down f)) ∧
    (∀ f, Good f → diff (K f) + K (diff f) = pull p (down f) - f)

variable {p : G →* D} (hp : Function.Surjective p) {s : D → G}

omit [Group G] [Group D] in
lemma pull_comp {S : Type} (p : G → D) (q : D → S) (f : C S) :
    pull p (pull q f) = pull (q ∘ p) f := by funext l; simp [pull]

lemma pull_id {S : Type} (f : C S) : pull id f = f := by funext l; simp [pull]

omit [Group G] [Group D] in
lemma pull_bound {f : C D} {n : ℕ} {a : ℝ} (p : G → D) (h : HasBound f n a) :
    HasBound (pull p f) n a := fun l hl => h _ (by simp [hl])

lemma pull_mul (p : G →* D) (x : G) (f : C D) :
    pull (x*·) (pull p f) = pull p (pull (p x*·) f) := by
  rw [pull_comp,pull_comp]
  congr 1; funext z; simp

lemma pull_trace (p : G →* D) (r : List G) (f : C D) :
    trace r (pull p f) = pull p (trace (r.map p) f) := by
  funext l
  change trace r (pull p f) l = trace (r.map p) f (l.map p)
  simp [trace,List.map_map,Function.comp_def,pull_mul]
  rfl

include hp in
lemma pull_invariant (U : Subgroup D) (f : C D) :
    Invariant (U.comap p) (pull p f) ↔ Invariant U f := by
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := hp x
    obtain ⟨s,hs⟩ := hp.hasRightInverse
    have e := congrArg (pull s) (h y hx)
    simp only [pull_mul,pull_comp s,hs.comp_eq_id,pull_id] at e
    exact e
  intro h x hx
  rw [pull_mul,h _ hx]

theorem isometry (hp : Function.Surjective p) (μ : Mean p.ker) : IsometricComparison p := by
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  let down (f : C G) := pull s (smooth μ f)
  have he (f : C G) (h : Good f) : pull p (down f) = smooth μ f := by
    funext l
    apply smooth_flat μ h
    simp [List.map_map,Function.comp_def,hs _]
  refine ⟨hp,diff_diff,pull_diff p,pull_cup p,pull_trace p,?_,pull_invariant hp,down,
    prism μ,?_,fun _ _ _ h => pull_bound s (h.smooth μ),fun _ _ _ h => h.prism μ,
    fun _ => rfl,?_,?_,?_,fun _ _ => prism_sub μ,?_,?_⟩
  · intro f n c
    refine ⟨fun h => ?_,pull_bound p⟩
    have e := pull_bound s h
    rwa [pull_comp,hs.comp_eq_id,pull_id] at e
  · intro f
    unfold down; rw [smooth_pull,pull_comp,hs.comp_eq_id,pull_id]
  · intro U f hf h
    rw [← pull_invariant hp,he f hf]
    intro x hx
    rw [pull_smooth,h _ hx]
  · intro U f h x hx
    rw [pull_prism,h _ hx]
  · intro f g hf hg
    unfold down; rw [smooth_sub μ hf hg]; rfl
  · intro f hf
    unfold down; rw [smooth_diff μ hf,pull_diff]
  intro f hf
  rw [he _ hf,prism_identity μ hf]

theorem abelian (hp : Function.Surjective p) (hc : ∀ x y : p.ker, x*y = y*x) :
    IsometricComparison p := by
  let : CommGroup p.ker := { (inferInstance : Group p.ker) with mul_comm := hc }
  exact isometry hp (Classical.choice (invariant_mean p.ker))

end ProfiniteFibres.Bounded
