module

public import Proofs.Detour

@[expose] public noncomputable section

namespace Cheeger.Speed.Route
open Classical Finset Street

variable {α ι H : Type} [Group H]

lemma bits : Fintype.card Bit = 2 := by simp [Bit,ZMod.card]
lemma avg_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → ℝ) :
    (Trial.uniform (A × B)).avg f =
      (Trial.uniform A).avg (fun a => (Trial.uniform B).avg (fun b => f (a,b))) := by
  simp only [Trial.avg_uniform,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul,
    div_eq_mul_inv,← sum_mul,mul_inv]
  ring

variable [Fintype α] [Nonempty α]
def decorate (α : Type) [Fintype α] [Nonempty α] : Option ι → Trial (Step α ι)
  | none => (Trial.uniform α).map Sum.inl
  | some i => (Trial.uniform (Bit × Bit)).map fun p => Sum.inr (i,p)

def fill (α : Type) [Fintype α] [Nonempty α] : List (Option ι) → Trial (List (Step α ι))
  | [] => .pure []
  | j::s => (decorate α j).bind fun a => (fill α s).map (List.cons a)

@[simp] lemma fill_cons (j : Option ι) (s) (f : List (Step α ι) → ℝ) :
    (fill α (j::s)).avg f =
      (decorate α j).avg (fun a => (fill α s).avg (fun w => f (a::w))) := by
  simp only [fill,Trial.avg_bind,Trial.avg_map]

lemma fill_all (s : List (Option ι)) : (fill α s).All (fun w => road w = s) := by
  induction s with
  | nil => exact rfl
  | cons j s ih =>
    cases j <;> simp only [fill,decorate,Trial.all_bind,Trial.all_map,Trial.all_uniform,
      road_hold,road_move,List.cons.injEq,true_and] <;> exact fun _ => ih

section
variable [Fintype ι] [Nonempty ι]
def plan (α ι : Type) [Fintype α] [Nonempty α] [Fintype ι] [Nonempty ι] :=
  (Trial.uniform (Step α ι)).map shadow
def lazy (α ι : Type) [Fintype α] [Fintype ι] : ℝ :=
  Fintype.card α / (Fintype.card (Step α ι):ℝ)

omit [Nonempty α] [Nonempty ι] in
lemma degree : Fintype.card (Step α ι) = Fintype.card α + 4*Fintype.card ι := by
  simp only [Step,Fintype.card_sum,Fintype.card_prod,bits]
  ring

lemma split_avg (f : Step α ι → ℝ) :
    (Trial.uniform (Step α ι)).avg f =
      lazy α ι * (Trial.uniform α).avg (fun a => f (.inl a)) +
      (1-lazy α ι) * (Trial.uniform ι).avg (fun i =>
        (Trial.uniform (Bit × Bit)).avg (fun p => f (.inr (i,p)))) := by
  have ha := Fintype.card_pos (α := α)
  have hi := Fintype.card_pos (α := ι)
  simp only [Trial.avg_uniform,Fintype.sum_sum_type,Fintype.sum_prod_type,lazy,
    degree,Fintype.card_prod,bits,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,← sum_mul]
  field_simp
  ring

lemma plan_avg (f : Option ι → ℝ) :
    (plan α ι).avg f = lazy α ι * f none +
      (1-lazy α ι) * (Trial.uniform ι).avg (fun i => f (some i)) := by
  rw [plan,Trial.avg_map,split_avg]
  simp only [shadow,Trial.avg_const]

lemma disintegrate (n : ℕ) (f : List (Step α ι) → ℝ) :
    (words (Step α ι) n).avg f = ((plan α ι).runs n).avg (fun s => (fill α s).avg f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Trial.runs_succ,Trial.runs_succ,split_avg,plan_avg]
    simp only [fill_cons,decorate,Trial.avg_map,ih]
    simp only [Trial.interchange (plan α ι |>.runs n) (Trial.uniform α),
      Trial.interchange (plan α ι |>.runs n) (Trial.uniform (Bit × Bit))]

end

def flipAt (x : H) (a : Bit) (f : H → Bit) (y : H) := (if x = y then a else 1)*f y
omit [Group H] in
lemma dark_flip (E : Finset H) (x : H) (a : Bit) (f : H → Bit) :
    dark E (flipAt x a f) ↔ dark (E.erase x) f ∧ (x ∈ E → a = (f x)⁻¹) := by
  constructor
  · intro h
    refine ⟨?_,fun hx => ?_⟩
    · intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      simpa [flipAt,Ne.symm ne] using h z hz
    simpa [flipAt,mul_eq_one_iff_eq_inv] using h x hx
  rintro ⟨q,r⟩ z hz
  by_cases e : z = x
  · subst z; simp [flipAt,r hz]
  simp [flipAt,Ne.symm e,q z (mem_erase.mpr ⟨e,hz⟩)]

def half (x : H) (E : Finset H) : ℝ := if x ∈ E then 1/2 else 1
omit [Group H] in
lemma half_pow (E : Finset H) (x : H) :
    half x E * (1/2)^(E.erase x).card = (1/2)^E.card := by
  by_cases e : x ∈ E
  · rw [half,ite_eq_left e,← pow_succ',card_erase_add_one e]
  simp [half,e]

omit [Group H] in
lemma avg_flip (E : Finset H) (x : H) (f : H → Bit) (c : ℝ) :
    (Trial.uniform Bit).avg (fun a => if dark E (flipAt x a f) then c else 0) =
      half x E * (if dark (E.erase x) f then c else 0) := by
  by_cases h : dark (E.erase x) f
  · by_cases e : x ∈ E
    · simp only [dark_flip,e,h,true_implies,true_and,half,ite_true,Trial.avg_uniform,
        Fintype.sum_ite_eq',bits,Nat.cast_ofNat]
      ring
    simp [dark_flip,e,half]
  simp [dark_flip,h]

variable (b : ι → H) (y x : H)
lemma fill_joint (s : List (Option ι)) (E : Finset H)
    (sub : E ⊆ foot b x s) (ne : finish b x s ∉ E) (W : List α → ℝ) :
    (fill α s).avg (fun u =>
      if dark E (fun z => markBit b z x u) then W (localWord b y x u) else 0) =
      (1/2)^E.card * (words α (holds b y x s)).avg W := by
  induction s generalizing E x W with
  | nil =>
    have e : E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      rw [finish_nil] at ne
      exact ne ((mem_singleton.mp (sub hz)) ▸ hz)
    subst E; simp [fill,localWord,holds,words]
  | cons j s ih =>
    cases j with
    | none =>
      rw [foot_none] at sub
      rw [finish_cons,jump_none,mul_one] at ne
      rw [fill_cons,decorate,Trial.avg_map,holds]
      by_cases h : x = y
      · simp only [markBit,localWord,ite_eq_left h,show ∀ a, _ from fun a => ih x E sub ne (fun u => W (a::u)),Trial.avg_mul,add_comm 1,
          words,Trial.runs_succ]
      simp only [markBit,localWord,ite_eq_right h,ih x E sub ne W,Trial.avg_const,zero_add]
    | some i =>
      rw [foot,jump_some] at sub
      rw [finish_cons,jump_some] at ne
      have sub' : (E.erase x).erase (x*b i) ⊆ foot b (x*b i) s := by
        intro z hz
        obtain ⟨_,hz⟩ := mem_erase.mp hz
        obtain ⟨e,hz⟩ := mem_erase.mp hz
        exact (mem_insert.mp (sub hz)).resolve_left e
      have ne' : finish b (x*b i) s ∉ (E.erase x).erase (x*b i) :=
        fun e => ne (mem_of_mem_erase (mem_of_mem_erase e))
      rw [fill_cons,decorate,Trial.avg_map,Trial.interchange]
      have eq (a d : Bit) (u : List (Step α ι)) :
          (fun z => markBit b z x (.inr (i,a,d)::u)) =
            flipAt x a (flipAt (x*b i) d (fun z => markBit b z (x*b i) u)) := by
        funext z; simp [markBit,flipAt,mul_assoc]
      simp only [avg_pair,eq,localWord]
      simp only [Trial.interchange (Trial.uniform Bit) (Trial.uniform Bit)
        (fun a d => if dark E (flipAt x a (flipAt (x*b i) d _)) then _ else _)]
      simp only [avg_flip,Trial.avg_mul,ih _ _ sub' ne' W,holds,← mul_assoc]
      rw [mul_assoc (half x E),half_pow,half_pow]

lemma fill_local (s : List (Option ι)) (W : List α → ℝ) :
    (fill α s).avg (fun u => W (localWord b y x u)) =
      (words α (holds b y x s)).avg W := by
  simpa using fill_joint b y x s ∅ (empty_subset _) (notMem_empty _) W

lemma fill_detour {s : List (Option ι)} (hy : y ∈ foot b x s)
    (W : List α → ℝ) (pos : ∀ u, 0 ≤ W u) :
    (fill α s).avg (fun u => W (localWord b y x u) *
      (detour b (finish b x s) (fun z => markBit b z x u) y : ℝ)) ≤
      (words α (holds b y x s)).avg W := by
  obtain ⟨S,sub,ne,p⟩ := chain b hy
  let V := (foot b x s).erase (finish b x s)
  have ss : S ⊆ V := fun z hz => mem_erase.mpr ⟨fun e => ne (e ▸ hz),sub hz⟩
  have hc : 0 ≤ (words α (holds b y x s)).avg W :=
    ((words α _).all_of_forall (fun _ => True.intro)).lower (fun u _ => pos u)
  have ind (E : Finset H) (ev : E ⊆ V) :=
    fill_joint b y x s E (ev.trans (erase_subset ..))
      (fun h => notMem_erase _ _ (ev h)) W
  simpa using p.expected ss (fill α s) (fun u z => markBit b z x u)
    (fun u => W (localWord b y x u)) (fun _ => pos _) _ hc
    (fun E ev => (ind E ev).trans (mul_comm ..)) ∅ (empty_subset _) (by simp)

end Cheeger.Speed.Route
