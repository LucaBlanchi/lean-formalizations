module

public import Proofs.Variables

@[expose] public noncomputable section

namespace Mnev.Layout
variable {W N K : Type} [Fintype W] [Fintype K] {c : Circuit W N K}

abbrev Later (W K : Type) [Fintype W] [Fintype K] := {i : Tag W K // 0 < num i}
def offset (i : Later W K) (m : Model c) := m.val (M i.val 0)
def index (i : Later W K) := num i.val

def ledger (c : Circuit W N K) := collect (sized c) offset

lemma know {f : K → MvPolynomial N ℤ} (C : Compiler c f) {B : Seed (Model c)}
    (keep : ∀ g, sized c g → B g)
    (i : Tag W K) (knowBase : 0 < num i → B (fun m => m.val (M i 0))) (j : Fin 5) :
    Rat B (fun m => m.val (M i j)) := by
  have b : Rat B (fun m => m.val (M i 0)) := by
    rcases Nat.eq_zero_or_pos (num i) with e|e
    · obtain rfl : i = start := num_inj e
      exact Rat.zero.congr fun m => m.property.origin.symm
    exact .source (knowBase e)
  have w : Rat B width := .source (keep _ (.inr rfl))
  exact (b.add (w.mul ((cell_rat C i j).mono keep))).congr (fun m => (read_cell m.property i j).symm)

lemma known {f : K → MvPolynomial N ℤ} (C : Compiler c f) (i : Mark W K) :
    Rat (ledger c) (fun m => m.val i) :=
  know C (fun _ z => .inl z) i.tag (fun h => .inr ⟨⟨i.tag,h⟩,rfl⟩) i.slot

lemma shift (m : Model c) (i : Later W K) (z : ℝ)
    (hz : ∀ j, num j < num i.val → m.val (M j 4) < z) :
    ∃ t, agree (prior (sized c) offset index (index i)) m t ∧ offset i t = z := by
  let δ := z - m.val (M i.val 0)
  let y (p : Mark W K) := if num p.tag < num i.val then m.val p else m.val p + δ
  have io := i.property
  have hy : StrictMono y := by
    rintro ⟨j,a⟩ ⟨k,b⟩ lt
    have e := m.property.mono lt
    change 5*num j+a.val < 5*num k+b.val at lt
    change (if num j < num i.val then m.val (M j a) else m.val (M j a) + δ) <
      (if num k < num i.val then m.val (M k b) else m.val (M k b) + δ)
    change m.val (M j a) < m.val (M k b) at e
    split <;> split
    · exact e
    · rename_i h g
      have l : M j a ≤ M j (K := K) 4 := by
        change 5*num j+a.val ≤ 5*num j+4
        omega
      have r : M i.val 0 ≤ M k b := by
        change 5*num i.val+0 ≤ 5*num k+b.val
        omega
      unfold δ
      linarith [hz j h,m.property.mono.monotone l,m.property.mono.monotone r]
    · omega
    exact add_lt_add_left e _
  have orig : y ⊥ = 0 := by
    change (if 0 < num i.val then m.val ⊥ else m.val ⊥ + δ) = 0
    rw [ite_eq_left io,m.property.origin]
  have cell (j a) : y (M j a) - y (M j 0) = width m * cells c (memory m.val) j a := by
    have e := read_cell m.property j a
    unfold width
    change (if num j < num i.val then m.val (M j a) else m.val (M j a) + δ) -
      (if num j < num i.val then m.val (M j 0) else m.val (M j 0) + δ) = _
    split <;> linarith
  obtain ⟨run,same⟩ := reconstruct (ok m.property) (width_pos m) hy orig cell
  refine ⟨⟨y,run⟩,?_,?_⟩
  · rintro _ ((g|rfl)|⟨j,h,rfl⟩)
    · exact same_vars (m' := ⟨y,run⟩) same.symm _ g
    · exact ((cell start 1).trans (mul_one _)).symm
    · exact (ite_eq_left h).symm
  change (if num i.val < num i.val then _ else m.val (M i.val 0)+δ) = z
  simp [δ]

lemma base_adds [Fintype N] {f : K → MvPolynomial N ℤ} (C : Compiler c f) :
    Adds (family (source c)) (ledger c) := by
  classical
  apply (add_scale C).trans
  have inj : Function.Injective (index (W := W) (K := K)) :=
    fun _ _ e => Subtype.ext (num_inj e)
  apply schedule _ _ _ inj
  intro i
  have cuts : AffineCuts (prior (sized c) offset index (index i))
      (fun m z => ∀ j, num j < num i.val → m.val (M j 4) < z) := by
    apply AffineCuts.all
    intro j
    apply AffineCuts.imply
    intro h
    exact AffineCuts.lower (know C (fun _ z => .inl z) j
      (fun t => .inr ⟨⟨j,t⟩,h,rfl⟩) 4)
  exact IntervalStep.ofCuts cuts (fun m _ h => m.property.mono (before h _ _))
    (fun m z => shift m i z)

lemma ledger_rat {S : Type} {B : Seed S} {m : S → Model c}
    (coords : ∀ i, Rat B (fun s => (m s).val i)) (g : Model c → ℝ) (hg : ledger c g) :
    Rat B (fun s => g (m s)) := by
  have w : Rat B (fun s => width (m s)) := (coords _).sub (coords _)
  have y (i) : Rat B (fun s => memory (m s).val i) :=
    ((coords _).sub (coords _)).div w (fun s => (width_pos _).ne')
  rcases hg with (((⟨i,rfl⟩|⟨i,rfl⟩)|rfl)|⟨i,rfl⟩)
  · exact (y _).sub (y _)
  · exact y _
  · exact w
  exact coords _

end Mnev.Layout
