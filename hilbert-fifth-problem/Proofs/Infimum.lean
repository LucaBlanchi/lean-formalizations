module
public import Proofs.Exit
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] {U Q : Set G} {w : G → ℝ} {a : ℝ}


section
omit [LocallyCompactSpace G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
theorem letter_bound (t : ℝ) (nn : ∀ q ∈ Q, 0 ≤ w q)
    (low : ∀ q ∈ Q, q ≠ 1 → t ≤ w q) {l : List G} (hl : letters Q l) (e : l.prod ≠ 1) :
    t ≤ cost w l := by
  induction l with
  | nil => simp at e
  | cons g l ih =>
    have u := hl g (by simp)
    have v : letters Q l := fun x hx => hl x (by simp [hx])
    change t ≤ w g + cost w l
    by_cases h : g = 1
    · exact le_add_of_nonneg_of_le (nn g u) (ih v (by simpa [h] using e))
    exact le_add_of_le_of_nonneg (low g u h) (cost_nonneg nn v)

theorem cut_word (o : 1 ∈ U) (nn : ∀ q, 0 ≤ w q) (pos : ∀ q, q ≠ 1 → 0 < w q)
    (s : ∀ q, w q⁻¹ = w q) (l : List G) (e : l.prod ∉ U) :
    ∃ (Q : Set G) (a : ℝ), Cut U Q w a ∧ a ≤ cost w l ∧
      ∃ r : List G, letters Q r ∧ r.prod ∉ U ∧ cost w r < 2*a := by
  obtain ⟨t,ht,u⟩ := threshold (l := l) (w := w) fun q _ => pos q
  let Q := {q : G | q ≠ 1 → t ≤ w q}
  let S := {c : ℝ | ∃ r : List G, letters Q r ∧ r.prod ∉ U ∧ c = cost w r}
  have z : cost w l ∈ S := ⟨l,u,e,rfl⟩
  have b : t ∈ lowerBounds S := by
    rintro _ ⟨r,k,m,rfl⟩
    exact letter_bound t (fun q _ => nn q) (fun _ x => x) k (by intro eq; apply m; rwa [eq])
  have p := ht.trans_le (le_csInf ⟨_,z⟩ b)
  refine ⟨Q,sInf S,⟨p,fun q _ => nn q,?_,?_⟩,csInf_le ⟨t,b⟩ z,?_⟩
  · intro q hq; exact ⟨fun ne => by rw [s]; exact hq (by simpa using ne),s q⟩
  · intro r hr k; by_contra x
    exact k.not_ge (csInf_le ⟨t,b⟩ (show cost w r ∈ S from ⟨r,hr,x,rfl⟩))
  obtain ⟨_,⟨r,v,a,rfl⟩,k⟩ := exists_lt_of_csInf_lt (s:=S) ⟨_,z⟩
    (show sInf S < 2*sInf S by linarith)
  exact ⟨r,v,a,k⟩

theorem repeated (l : List G) (h : letters Q l) (w : G → ℝ) (n : ℕ) :
    ∃ r : List G, letters Q r ∧ r.prod = l.prod^n ∧ cost w r = n * cost w l := by
  induction n with
  | zero => exact ⟨[],by simp [cost,letters]⟩
  | succ n ih =>
    obtain ⟨r,p,e,c⟩ := ih
    refine ⟨r++l,?_,by rw [List.prod_append,e,pow_succ],?_⟩
    · intro z hz; exact (List.mem_append.mp hz).elim (p z) (h z)
    simp [cost,Nat.cast_succ,add_mul] at c ⊢
    rw [c]
end
end Gleason
