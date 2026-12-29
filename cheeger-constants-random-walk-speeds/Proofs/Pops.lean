module
public import Proofs.Stacks

@[expose] public section
noncomputable section
namespace Cheeger.Stacks
open List Function Classical
variable {X : Type} {R : X → X → Prop}

def pops (R : X → X → Prop) (s : Store X) (x : X) :=
  (s x).val.head? = some (tag R x s)

theorem pushed {s : Store X} {x : X} (h : ¬pops R s x) : pops R (step R x s) x := by
  unfold pops at *
  rw [unchanged R x x s (Or.inl rfl)]
  simp [step,flip,h]

theorem reduce (sym : ∀ i j, R i j → R j i) (w : List X) :
    ∃ v, ¬Shortenable R v ∧ run R v = run R w := by
  by_cases hs : Shortenable R w
  · obtain ⟨a,b,c,x,rfl,hb⟩ := hs
    have hc : Commute (toggle R x) (b.map (toggle R)).prod := by
      apply Commute.list_prod_right
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      exact commute R sym x y (hb _ hy)
    obtain ⟨v,hv,he⟩ := reduce sym (a ++ (b ++ c))
    refine ⟨v,hv,he.trans ?_⟩
    unfold run
    simp only [map_append,map_cons,prod_append,prod_cons]
    rw [← mul_assoc (toggle R x),hc.eq,mul_assoc (b.map (toggle R)).prod,
      ← mul_assoc (toggle R x),invol,one_mul]
  exact ⟨_,hs,rfl⟩
termination_by w.length
decreasing_by simp_all only [length_append,length_cons]; omega

theorem prefix_free {w : List X} (h : ¬Shortenable R w) {x y : X}
    (hne : x ≠ y) (nr : ¬R x y) (p : pops R (run R w) x) :
    ∃ a b, w = a ++ x :: b ∧ y ∉ a := by
  obtain ⟨size,top⟩ := grow h
  obtain ⟨a,b,e,_,et⟩ := top _ _ p
  refine ⟨a,b,e,?_⟩
  have eq := congrFun et y
  simp [tag,hne.symm,nr,size] at eq
  rw [e,count_append,count_cons] at eq
  intro hy
  have := count_pos_iff.mpr hy
  omega

theorem incompatible {x y : X} {a b c d : List X} (hne : x ≠ y)
    (hy : y ∉ a) (hx : x ∉ c) (e : a ++ x :: b = c ++ y :: d) : False := by
  induction a generalizing c with
  | nil => cases c <;> simp_all
  | cons i a ih =>
    cases c with
    | nil => simp_all
    | cons j c =>
      simp only [cons_append,cons.injEq] at e
      exact ih (fun h => hy (mem_cons_of_mem _ h)) (fun h => hx (mem_cons_of_mem _ h)) e.2

def reachable (R : X → X → Prop) (s : Store X) := ∃ w, s = run R w

theorem after {s : Store X} (h : reachable R s) (x : X) : reachable R (step R x s) := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨x :: w,rfl⟩

theorem both (sym : ∀ i j, R i j → R j i) {s : Store X} (h : reachable R s) {x y : X}
    (hx : pops R s x) (hy : pops R s y) (hne : x ≠ y) : R x y := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨v,hv,e⟩ := reduce sym w
  rw [← e] at hx hy
  by_contra nr
  obtain ⟨a,b,e₁,ha⟩ := prefix_free hv hne nr hx
  obtain ⟨c,d,e₂,hc⟩ := prefix_free hv hne.symm (fun he => nr (sym _ _ he)) hy
  exact incompatible hne ha hc (e₁.symm.trans e₂)

end Cheeger.Stacks
