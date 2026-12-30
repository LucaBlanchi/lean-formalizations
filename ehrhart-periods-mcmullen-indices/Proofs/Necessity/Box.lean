module
public import Proofs.Necessity.Packet

@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

open Pull
variable {ι J : Type} [Fintype ι] [Fintype J] [LinearOrder J]
  {m i : J} {s A : Finset J} {w v : J → ℝ} {V : J → ι → ℝ} {n : ℤ} {E : J → ℕ}
variable {D h d r k : ℕ}

def ht (m : J) (h D : ℕ) (i : J) := if i = m then h else D

def Box (m : J) (s : Finset J) (h D : ℕ) (w : J → ℝ) :=
  (0 ≤ w m ∧ w m < h) ∧ (∀ i ∈ s, i ≠ m → 0 < w i ∧ w i ≤ D) ∧ ∀ i ∉ s, w i = 0

def SumClass (D r : ℕ) (w : J → ℝ) := ∃ l : ℤ, ∑ i,w i = (l:ℝ)*D + r

omit [Fintype ι] in
theorem packet_iff (hm : m ∈ s) :
    w ∈ packet V m s (ht m h D) D r ↔ Box m s h D w ∧ Grid (bary V w) ∧ SumClass D r w := by
  constructor
  · rintro ⟨l,⟨hw,ha⟩,he,hg,hs⟩
    refine ⟨⟨⟨hw _,by simpa [ht] using (hs m hm).2 rfl⟩,?_,?_⟩,hg,l,by simpa using he⟩
    · exact fun i hi e => ⟨((ha i).mp hi).resolve_left e,by simpa [ht,e] using (hs i hi).1⟩
    exact fun i hi => (hw i).eq_of_not_lt (fun p => hi ((ha i).mpr (.inr p))) |>.symm
  rintro ⟨⟨hw,ha,hz⟩,hg,l,he⟩
  refine ⟨l,⟨?_,?_⟩,by push_cast;exact he,hg,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · by_cases h : i = m
      · exact h.symm ▸ hw.1
      exact (ha i hi h).1.le
    rw [hz i hi]
  · intro i
    by_cases hi : i ∈ s
    · exact iff_of_true hi (or_iff_not_imp_left.mpr fun e => (ha i hi e).1)
    have ne : i ≠ m := fun e => hi (e.symm ▸ hm)
    simp [hi,hz i hi,ne]
  · intro i hi
    by_cases e : i = m
    · subst i; simp [Pull.Small,ht,hw.2,hw.2.le]
    simp [Pull.Small,ht,e,(ha i hi e).2]

def roll (m : J) (s : Finset J) (_D : ℕ) (v w : J → ℝ) :=
  s.filter (fun i => i ≠ m ∧ v i ≤ w i)

def warp (m : J) (s : Finset J) (D : ℕ) (v w : J → ℝ) (i : J) :=
  (v i-w i) + if i ∈ roll m s D v w then (D:ℝ) else 0

omit [Fintype J] in
theorem warp_m : warp m s D v w m = v m - w m := by simp [warp,roll]

omit [Fintype J] in
theorem warp_box (hw : Box m s h D w) (hm : 0 ≤ v m - w m ∧ v m - w m < h)
    (hu : ∀ i ∈ s, i ≠ m → 0 < v i ∧ v i ≤ D) (hz : ∀ i ∉ s, v i = 0) :
    Box m s h D (warp m s D v w) := by
  refine ⟨by rw [warp_m]; exact hm,?_,fun i hi => by simp [warp,roll,hi,hz i hi,hw.2.2 i hi]⟩
  intro i hi ne
  obtain ⟨a,b⟩ := hu i hi ne
  obtain ⟨c,d⟩ := hw.2.1 i hi ne
  simp only [warp,roll,mem_filter,hi,Ne,ne,not_false_eq_true,true_and]
  split <;> constructor <;> linarith

omit [Fintype J] in
theorem warp_inj {u : J → ℝ} (hw : Box m s h D w) (hu : Box m s h D u)
    (eq : warp m s D v w = warp m s D v u) : w = u := by
  ext i
  have he := congrFun eq i
  by_cases e : i = m
  · subst i; rw [warp_m,warp_m] at he; linarith
  by_cases hi : i ∈ s
  · obtain ⟨a,b⟩ := hw.2.1 i hi e
    obtain ⟨c,d⟩ := hu.2.1 i hi e
    unfold warp at he
    split_ifs at he <;> linarith
  rw [hw.2.2 i hi,hu.2.2 i hi]

end EhrhartCaps.Nec
