module

public import Proofs.Route

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {α ι H : Type} [Group H] (b : ι → H)
variable (y x : H) (u : List (Step α ι))

def dropAt : H → List (Step α ι) → List (Step α ι)
  | _, [] => []
  | z, .inl a::w => if z = y then dropAt z w else .inl a::dropAt z w
  | z, .inr p::w => .inr p::dropAt (z*b p.1) w

lemma dropAt_length : (dropAt b y x u).length + (localWord b y x u).length = u.length := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | inl a => specialize ih x
               by_cases e : x = y <;> simp_all only [dropAt,localWord,ite_true,ite_false,List.length_cons]
               <;> omega
    | inr p =>
      simp only [dropAt,localWord,List.length_cons]
      specialize ih (x*b p.1)
      omega

@[simp] lemma dropAt_finish : finish b x (road (dropAt b y x u)) = finish b x (road u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | inl a => simp only [dropAt]; split <;> simp [ih]
    | inr p => simp [dropAt,ih]

@[simp] lemma dropAt_mark (z : H) : markBit b z x (dropAt b y x u) = markBit b z x u := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | inl a => simp only [dropAt]; split <;> simp [markBit,ih]
    | inr p => rcases p with ⟨i,c,d⟩; simp [dropAt,markBit,ih]

@[simp] lemma dropAt_foot : foot b x (road (dropAt b y x u)) = foot b x (road u) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | inl a => simp only [dropAt]; split <;> simp [ih]
    | inr p =>
      simp only [dropAt,road_move]
      rw [foot,foot,jump_some,ih]

lemma dropAt_local (z : H) : localWord b z x (dropAt b y x u) =
    if z = y then [] else localWord b z x u := by
  induction u generalizing x with
  | nil => simp [dropAt,localWord]
  | cons a u ih =>
    cases a with
    | inl a =>
      by_cases e : x = y
      · subst x
        rw [dropAt,ite_eq_left (rfl : y = y),ih,localWord]
        by_cases f : z = y
        · rw [ite_eq_left f,ite_eq_left f]
        rw [ite_eq_right (Ne.symm f)]
      rw [dropAt,ite_eq_right e,localWord,localWord,ih]
      by_cases f : z = y
      · rw [ite_eq_left f,ite_eq_left f,ite_eq_right (by rw [f]; exact e)]
      rw [ite_eq_right f,ite_eq_right f]
    | inr p => simp [dropAt,localWord,ih]

lemma split_at (h : y ∈ foot b x (road u)) :
    ∃ v w, u = v ++ w ∧ finish b x (road v) = y := by
  induction u generalizing x with
  | nil => exact ⟨[],[],rfl,by simpa [foot,eq_comm] using h⟩
  | cons a u ih =>
    change y ∈ foot b x (shadow a :: road u) at h
    rw [foot,mem_insert] at h
    rcases h with rfl|e
    · exact ⟨[],_,rfl,finish_nil ..⟩
    obtain ⟨v,w,rfl,q⟩ := ih _ e
    exact ⟨a::v,w,rfl,(finish_cons ..).trans q⟩

def Sym := ∀ i, ∃ j, b j = (b i)⁻¹

/-- A path of a specified length between two base points. -/
inductive Link (y : H) : H → ℕ → Prop
  | nil : Link y y 0
  | next {x n} (i : ι) : Link y x n → Link y (x*b i) (n+1)

theorem block (hs : Sym b) {n : ℕ} (p : Link b y x n) (r : List α) :
    ∃ u : List (Step α ι), u.length = r.length + 2*n ∧ finish b x (road u) = x ∧
      (∀ z, markBit b z x u = 1) ∧ (∀ z, localWord b z x u = if z = y then r else []) := by
  induction p with
  | nil =>
    refine ⟨r.map Sum.inl,by simp,?_,?_,?_⟩
    · induction r <;> simp_all
    · intro z; induction r <;> simp_all [markBit]
    intro z
    induction r with
    | nil => simp [localWord]
    | cons a r ih =>
      by_cases f : z = y
      · subst z; simp [localWord,ih]
      simp [localWord,f,Ne.symm f,ih]
  | @next x n i p ih =>
    obtain ⟨w,hw,q,a,c⟩ := ih
    obtain ⟨j,hj⟩ := hs i
    refine ⟨.inr (j,1,1)::(w++[.inr (i,1,1)]),by simp; omega,?_,?_,?_⟩
    · simp [hj,q]
    · intro z; simp [markBit,hj,bit_append,a]
    intro z; simp [localWord,hj,local_append,c]

theorem edit (hs : Sym b) {n : ℕ} (p : Link b y x n)
    (hx : x ∈ foot b 1 (road u)) (r : List α) :
    ∃ w : List (Step α ι),
      w.length + (localWord b y 1 u).length = u.length + r.length + 2*n ∧
      finish b 1 (road w) = finish b 1 (road u) ∧
      (∀ z, markBit b z 1 w = markBit b z 1 u) ∧
      (∀ z, localWord b z 1 w = if z = y then r else localWord b z 1 u) := by
  obtain ⟨v,w,d,q⟩ := split_at b x 1 (dropAt b y 1 u) (by rwa [dropAt_foot])
  obtain ⟨l,hl,e,a,c⟩ := block b y x hs p r
  refine ⟨v++l++w,?_,?_,?_,?_⟩
  · have := dropAt_length b y 1 u
    rw [d,List.length_append] at this
    simp only [List.length_append]
    omega
  · simp only [road_append,finish_append,q,e]
    simpa only [d,road_append,finish_append,q] using dropAt_finish b y 1 u
  · intro z
    simpa only [d,bit_append,road_append,finish_append,q,e,a,mul_one] using
      dropAt_mark b y 1 u z
  intro z
  have t := dropAt_local b y 1 u z
  rw [d,local_append,q] at t
  simp only [local_append,road_append,finish_append,q,e,c]
  by_cases h : z = y
  · simp only [ite_eq_left h,List.append_eq_nil_iff] at t
    simp only [ite_eq_left h,t.1,t.2,List.nil_append,List.append_nil]
  simpa only [ite_eq_right h,List.append_nil] using t

end Cheeger.Speed.Route
