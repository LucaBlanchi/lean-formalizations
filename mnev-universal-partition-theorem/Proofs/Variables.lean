module

public import Proofs.Print

@[expose] public noncomputable section

namespace Mnev.Layout
variable {W N K : Type} [Fintype W] [Fintype K] {c : Circuit W N K}

abbrev Model (c : Circuit W N K) := {x // Run (program c) x}

def source (c : Circuit W N K) (m : Model c) := c.extract (memory m.val)
def lower (c : Circuit W N K) (i : N) (m : Model c) := memory m.val (c.input i false)
def width (m : Model c) := scale m.val
def vars (c : Circuit W N K) := collect (family (source c)) (lower c)
def sized (c : Circuit W N K) := extend (vars c) (width (c := c))

lemma width_pos (m : Model c) : 0 < width m := scl_pos m.property

lemma stored {y : W → ℝ} (h : c.Ok y) : ∃ m : Model c, memory m.val = y := by
  obtain ⟨x,hx,o,z⟩ := print_exists h
  obtain ⟨r,e⟩ := reconstruct h zero_lt_one hx o (fun i j => by simpa using z i j)
  exact ⟨⟨x,r⟩,e⟩

lemma free_coords {f : K → MvPolynomial N ℤ} (C : Compiler c f) (x q : N → ℝ)
    (hq : ∀ i, 1 < q i ∧ 1 < q i + x i) :
    ∃ m : Model c, source c m = x ∧ ∀ i, lower c i m = q i := by
  let z (i : N) (b : Bool) := if b then q i + x i else q i
  have gt (i : N) (b : Bool) : 1 < z i b := by cases b; exact (hq i).1; exact (hq i).2
  obtain ⟨y,h,e⟩ := C.arbitrary z gt
  obtain ⟨m,hm⟩ := stored h
  refine ⟨m,?_,?_⟩
  · funext i; simp [source,Circuit.extract,hm,e,z]
  intro i; simp [lower,hm,e,z]

lemma above (m : Model c) (i : N) :
    1 < lower c i m ∧ 1 < lower c i m + source c m i := by
  refine ⟨gt m.property _,?_⟩
  simp only [source,Circuit.extract,lower,add_sub_cancel]
  exact gt m.property _

lemma rat_source (c : Circuit W N K) (i : N) :
    Rat (family (source c)) (fun m => source c m i) := .source ⟨i,rfl⟩

lemma extras [Fintype N] {f : K → MvPolynomial N ℤ} (C : Compiler c f) :
    Adds (family (source c)) (vars c) := by
  classical
  let r (i : N) := (Fintype.equivFin N i).val
  have hr : Function.Injective r := fun _ _ h => (Fintype.equivFin N).injective (Fin.ext h)
  apply schedule _ _ _ hr
  intro i
  have rx : Rat (prior (family (source c)) (lower c) r (r i)) (fun m => source c m i) :=
    .source (.inl ⟨i,rfl⟩)
  apply IntervalStep.ofCuts ((AffineCuts.lower Rat.one).and
    (AffineCuts.lower (Rat.one.sub rx)))
  · intro m
    exact ⟨(above m i).1,by linarith [(above m i).2]⟩
  intro m t ht
  let q := Function.update (fun j => lower c j m) i t
  have hq (j : N) : 1 < q j ∧ 1 < q j + source c m j := by
    by_cases e : j = i
    · subst j; rw [show q i = t from Function.update_self _ _ _]
      exact ⟨ht.1,by linarith [ht.2]⟩
    rw [show q j = _ from Function.update_of_ne e _ _]
    exact above m j
  obtain ⟨m',u,v⟩ := free_coords C (source c m) q hq
  refine ⟨m',?_,(v i).trans (Function.update_self _ _ _)⟩
  rintro g (⟨j,rfl⟩|⟨j,hj,rfl⟩)
  · exact (congrFun u j).symm
  have ne : j ≠ i := fun e => hj.ne (congrArg r e)
  exact ((v j).trans (Function.update_of_ne ne _ _)).symm

lemma rescale (m : Model c) {d : ℝ} (hd : 0 < d) :
    ∃ m' : Model c, memory m'.val = memory m.val ∧ width m' = d := by
  obtain ⟨x,hx,o,z⟩ := print_exists (ok m.property)
  let y (t : Mark W K) := d*x t
  have c₀ : ∀ i j, y (M i j) - y (M i 0) = d * cells c (memory m.val) i j :=
    fun i j => by simp only [y,← mul_sub,z i j]
  obtain ⟨r,e⟩ := reconstruct (ok m.property) hd (x := y)
    (fun _ _ lt => mul_lt_mul_of_pos_left (hx lt) hd) (by simp [y,o]) c₀
  exact ⟨⟨y,r⟩,e,(c₀ start 1).trans (mul_one _)⟩

lemma same_vars {m m' : Model c} (e : memory m.val = memory m'.val) : agree (vars c) m m' := by
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) <;> simp only [source,lower,e]

lemma add_scale [Fintype N] {f : K → MvPolynomial N ℤ} (C : Compiler c f) :
    Adds (family (source c)) (sized c) := by
  apply (extras C).step
  apply IntervalStep.ofCuts (AffineCuts.lower Rat.zero) width_pos
  intro m d h
  obtain ⟨s,e,u⟩ := rescale m h
  exact ⟨s,same_vars e.symm,u⟩

lemma memories {f : K → MvPolynomial N ℤ} (C : Compiler c f) (i : W) :
    Rat (sized c) (fun m : Model c => memory m.val i) := by
  apply C.rational (fun m : Model c => ok m.property)
  intro j b
  have r : Rat (sized c) (lower c j) := .source (.inl (.inr ⟨j,rfl⟩))
  cases b
  · exact r
  exact (r.add ((rat_source c j).mono (fun _ e => .inl (.inl e)))).congr (fun t =>
    by simp [lower,source,Circuit.extract])

lemma cell_rat {f : K → MvPolynomial N ℤ} (C : Compiler c f) (i : Tag W K) (j : Fin 5) :
    Rat (sized c) (fun m : Model c => cells c (memory m.val) i j) := by
  have r := memories C
  have a (k : W) := (Rat.one (B := sized c)).div (r k)
    (fun t => (zero_lt_one.trans (gt t.property k)).ne')
  have std : Rat (sized c) (fun _ => row5 1 2 3 4 j) := by
    fin_cases j
    · exact Rat.zero
    · exact Rat.one
    · exact Rat.two
    · exact Rat.three
    · exact (Rat.two.add Rat.two).congr (fun _ => by change (2 : ℝ)+2 = 4; norm_num)
  rcases i with _|i|i|k
  · exact std
  · fin_cases j
    · exact Rat.zero
    · exact a i
    · exact Rat.one
    · exact r i
    · exact (r i).add Rat.one
  · simp only [cells]
    cases c.gate i with
    | input | two | three => exact std
    | add u v =>
      fin_cases j
      · exact Rat.zero
      · exact r u
      · exact (r u).add (r v)
      · exact ((r u).add (r v)).add Rat.one
      · exact ((r u).add (r v)).add Rat.two
    | mul u v =>
      fin_cases j
      · exact Rat.zero
      · exact a u
      · exact Rat.one
      · exact r v
      · exact (r u).mul (r v)
  · fin_cases j
    · exact Rat.zero
    · exact r (c.pos k)
    · exact (r (c.pos k)).add (r (c.neg k))
    · exact ((r (c.pos k)).add (r (c.neg k))).add Rat.one
    · exact ((r (c.pos k)).add (r (c.neg k))).add Rat.two

end Mnev.Layout
