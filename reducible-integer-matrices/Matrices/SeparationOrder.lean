module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Order

@[expose] public section


/-! Elimination order for the strictly upper triangular blocks of §3. -/
namespace Matrices

abbrev UpperPair (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}

variable {n : ℕ}

def separation (a : UpperPair n) : ℕ := a.val.2.val - a.val.1.val

theorem separation_split {i k j : Fin n} (hik : i < k) (hkj : k < j) :
    separation (n := n) ⟨(i,k), hik⟩ < separation (n := n) ⟨(i,j), hik.trans hkj⟩ ∧
    separation (n := n) ⟨(k,j), hkj⟩ < separation (n := n) ⟨(i,j), hik.trans hkj⟩ := by
  simp only [separation]
  omega

theorem exists_separation_order (n : ℕ) :
    ∃ l : List (UpperPair n), l.Nodup ∧ (∀ a, a ∈ l) ∧
      l.Pairwise (fun a b => separation b ≤ separation a) := by
  suffices ∀ s : Finset (UpperPair n), ∃ l : List (UpperPair n), l.Nodup ∧
      (∀ a, a ∈ l ↔ a ∈ s) ∧ l.Pairwise (fun a b => separation b ≤ separation a) by
    obtain ⟨l,hl,hm,ho⟩ := this Finset.univ
    exact ⟨l,hl,fun a => (hm a).mpr (Finset.mem_univ _),ho⟩
  intro s
  refine Finset.induction_on_max_value separation s ⟨[], by simp⟩ ?_
  rintro a t ha hmax ⟨l,hl,hm,ho⟩
  exact ⟨a :: l, List.nodup_cons.mpr ⟨fun h => ha ((hm a).mp h), hl⟩,
    fun b => by simp [hm], List.pairwise_cons.mpr ⟨fun b hb => hmax b ((hm b).mp hb), ho⟩⟩

/-- At each elimination step all strictly shorter pairs are still available. -/
theorem separation_induction {P : Finset (UpperPair n) → Prop} (h0 : P ∅)
    (step : ∀ a s, a ∉ s → (∀ b ∈ s, separation b ≤ separation a) →
      (∀ b, separation b < separation a → b ∈ s) → P s → P (insert a s)) :
    P Finset.univ := by
  suffices ∀ s : Finset (UpperPair n),
      (∀ a ∈ s, ∀ b, separation b < separation a → b ∈ s) → P s by
    exact this _ fun _ _ _ _ => Finset.mem_univ _
  intro s
  refine Finset.induction_on_max_value separation s (fun _ => h0) ?_
  intro a t ha hmax ih h
  have hs : ∀ b, separation b < separation a → b ∈ t := by
    intro b hb
    exact (Finset.mem_insert.mp (h a (Finset.mem_insert_self _ _) b hb)).resolve_left
      (fun he => (ne_of_lt hb) (congrArg separation he))
  exact step a t ha hmax hs (ih fun b hb c hc => hs c (hc.trans_le (hmax b hb)))

end Matrices
