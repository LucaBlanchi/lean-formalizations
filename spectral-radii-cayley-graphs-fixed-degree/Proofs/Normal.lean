module
public import Proofs.Stacks
public import Proofs.Model

@[expose] public section
open List Function Classical
namespace SpectralRadii.Stacks
variable {X : Type} {R : X → X → Prop}

def Shortenable (R : X → X → Prop) (w : List X) : Prop :=
  ∃ (a b c : List X) (x : X), w = a ++ x :: (b ++ x :: c) ∧ ∀ y ∈ b, R x y

/-- On a word with no permitted cancellation, no stack ever pops. -/
theorem grow {w : List X} (h : ¬ Shortenable R w) :
    (∀ y, (run R w y).val.length = w.count y) ∧
    ∀ x z, (run R w x).val.head? = some z →
      ∃ a b, w = a ++ x :: b ∧ x ∉ a ∧ z = fun y => if y = x ∨ R x y then 0 else b.count y := by
  induction w with
  | nil => exact ⟨fun _ => rfl,fun _ _ h' => by cases h'⟩
  | cons i l ih =>
    have hl : ¬ Shortenable R l := by
      rintro ⟨a,b,c,x,rfl,hb⟩
      exact h ⟨i::a,b,c,x,rfl,hb⟩
    obtain ⟨size,top⟩ := ih hl
    have push : (run R l i).val.head? ≠ some (tag R i (run R l)) := by
      intro he
      obtain ⟨a,b,e,hi,ht⟩ := top _ _ he
      apply h
      refine ⟨[],a,b,i,by simp [e],?_⟩
      intro y hy
      by_contra hb
      have ne : y ≠ i := fun ey => hi (ey ▸ hy)
      have eq := congrFun ht y
      simp [tag,ne,hb,size] at eq
      rw [e,count_append,count_cons] at eq
      have := count_pos_iff.mpr hy
      omega
    constructor
    · intro y
      rw [run_cons,count_cons]
      by_cases ey : y = i
      · subst y; simp [step,flip,push,size]
      · simp [step,update_of_ne ey,size,Ne.symm ey]
    · intro x z hz
      rw [run_cons] at hz
      by_cases ex : x = i
      · subst x
        simp [step,flip,push] at hz
        exact ⟨[],l,rfl,by simp,by rw [← hz]; funext t; simp [tag,size]⟩
      · simp only [step,update_of_ne ex] at hz
        obtain ⟨a,b,e,ha,hb⟩ := top _ _ hz
        exact ⟨i::a,b,by rw [e]; rfl,by simp [ex,ha],hb⟩

end SpectralRadii.Stacks

namespace SpectralRadii.Stacks
variable {X : Type} {R : X → X → Prop}

theorem reduction (sym : ∀ i j, R i j → R j i) (w : List X)
    (h : (w.map (toggle R)).prod = 1) : Erases R w := by
  by_cases hs : Shortenable R w
  · obtain ⟨a,b,c,x,rfl,hb⟩ := hs
    have hc : Commute (toggle R x) (b.map (toggle R)).prod := by
      apply Commute.list_prod_right
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      exact commute R sym x y (hb _ hy)
    refine .cancel a b c x hb (reduction sym _ ?_)
    simp only [map_append, map_cons,prod_append,prod_cons] at h ⊢
    rw [← mul_assoc (toggle R x), hc.eq,mul_assoc (b.map (toggle R)).prod,
      ← mul_assoc (toggle R x),invol,one_mul,← mul_assoc] at h
    exact h
  · cases w with
    | nil => exact .empty
    | cons x l =>
      have he := (grow hs).1 x
      rw [run,h] at he
      simp [zeroStore] at he
termination_by w.length
decreasing_by simp_all only [length_append,length_cons]; omega

end SpectralRadii.Stacks

namespace SpectralRadii

/-- Graph-product normal form from the stack action. -/
theorem normal_form {P : Type} [Group P] (D : Set P) : NormalForm D := by
  have sym : ∀ x y, edge D x y → edge D y x := fun _ _ h => Or.symm h
  intro w h
  exact ⟨Equiv.Perm (Stacks.Store P),inferInstance,Stacks.toggle (edge D),
    Stacks.invol _,Stacks.commute _ sym,fun he => h (Stacks.reduction sym w he)⟩

end SpectralRadii
