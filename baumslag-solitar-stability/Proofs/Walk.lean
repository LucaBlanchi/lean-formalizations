module
public import Proofs.Words
@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Classical

open Letter

def step : Letter → ℤ
  | up => 1 | down => -1 | _ => 0
def ht (w : Word) : ℤ := (w.map step).sum
@[simp] theorem ht_app (v w : Word) : ht (v++w) = ht v + ht w := by simp [ht]
@[simp] theorem ht_cons (a : Letter) (w : Word) : ht (a::w) = step a + ht w := by simp [ht]
@[simp] theorem ht_nil : ht [] = 0 := rfl

def Good (w : Word) := ∀ u v : Word, w = u ++ v → 0 ≤ ht u

theorem minimum_cut (w : Word) :
    ∃ a b : Word, w = a ++ b ∧ ∀ u v : Word, w = u ++ v → ht a ≤ ht u := by
  induction w with
  | nil =>
    refine ⟨[],[],rfl,?_⟩
    intro u v e
    simp at e; simp [e.1]
  | cons x w ih =>
    obtain ⟨a,b,rfl,h⟩ := ih
    by_cases c : ht (x::a) ≤ 0
    · refine ⟨x::a,b,rfl,?_⟩
      rintro (_|⟨y,u⟩) v e
      · exact c
      simp only [List.cons_append,List.cons.injEq] at e
      rw [ht_cons,ht_cons,e.1]
      exact add_le_add_right (h _ _ e.2) _
    refine ⟨[],x::(a++b),rfl,?_⟩
    rintro (_|⟨y,u⟩) v e
    · exact le_rfl
    simp only [List.cons_append,List.cons.injEq] at e
    have := h _ _ e.2
    rw [ht_cons,e.1] at c
    rw [ht_nil,ht_cons]; omega

theorem rotation {w : Word} (h : ht w = 0) :
    ∃ a b : Word, w = a ++ b ∧ Good (b++a) := by
  obtain ⟨a,b,rfl,m⟩ := minimum_cut w
  refine ⟨a,b,rfl,?_⟩
  intro u v e
  rw [ht_app] at h
  rcases List.append_eq_append_iff.mp e with ⟨s,rfl,_⟩|⟨s,rfl,_⟩
  · have := m s (v++b) (by simp_all only [List.append_assoc])
    rw [ht_app]; omega
  have := m (a++u) s (List.append_assoc _ _ _).symm
  rw [ht_app] at this
  omega

theorem cross {w : Word} (h : ¬Good w) :
    ∃ a b : Word, w = a ++ down :: b ∧ Good a ∧ ht a = 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    exfalso; apply h; intro u v e; simp at e; simp [e.1]
  | append_singleton w x ih =>
    by_cases k : Good w
    · refine ⟨w,[],?_,k,?_⟩
      all_goals
        unfold Good at h
        push Not at h
        obtain ⟨u,v,e,hn⟩ := h
        have hw := k w [] (by simp)
        rcases List.append_eq_append_iff.mp e with ⟨s,rfl,he⟩|⟨s,rfl,_⟩
        · cases s with
          | nil => simp at hn; omega
          | cons y s =>
            simp at he
            obtain ⟨rfl,rfl,rfl⟩ := he
            rw [ht_app,ht_cons,ht_nil] at hn
            cases x <;> simp [step] at * <;> omega
        exact (hn.not_ge (k u s rfl)).elim
    obtain ⟨a,b,rfl,ha,hb⟩ := ih k
    exact ⟨a,b++[x],by simp,ha,hb⟩

inductive Walk (q : ℤ) : Word → ℤ → Prop
  | empty : Walk q [] 0
  | pos : Walk q [plus] 1
  | neg : Walk q [minus] (-1)
  | join {u v i j} : Walk q u i → Walk q v j → Walk q (u++v) (i+j)
  | wrap {u i} : Walk q u i → Walk q (up :: (u ++ [down])) (q*i)

theorem parse (q : ℤ) (w : Word) (h : ht w = 0) (k : Good w) :
    ∃ i : ℤ, Walk q w i := by
  cases w with
  | nil => exact ⟨_,.empty⟩
  | cons x w =>
    have tail (e : step x = 0) : ∃ i : ℤ, Walk q w i := by
      apply parse q w
      · simpa [e] using h
      intro a b d
      simpa [e] using k (x::a) b (by rw [d]; rfl)
    rw [ht_cons] at h
    cases x with
    | plus =>
      obtain ⟨i,p⟩ := tail rfl
      exact ⟨_,.join .pos p⟩
    | minus =>
      obtain ⟨i,p⟩ := tail rfl
      exact ⟨_,.join .neg p⟩
    | down =>
      have := k [down] w rfl
      simp [step] at this
    | up =>
      obtain ⟨a,b,rfl,ka,ha⟩ := cross (w := w) (by
        intro hg; have := hg w [] (by simp); simp [step] at h; omega)
      have hb : ht b = 0 := by simp [ha,step] at h; omega
      have kb : Good b := by
        intro u v e
        simpa [ha,step,add_assoc] using k (up::(a++down::u)) v (by simp [e])
      obtain ⟨i,p⟩ := parse q a ha ka
      obtain ⟨j,r⟩ := parse q b hb kb
      exact ⟨_,by simpa using Walk.join (Walk.wrap p) r⟩
termination_by w.length
decreasing_by all_goals simp_all only [List.length_cons,List.length_append]; omega
end BSStability
