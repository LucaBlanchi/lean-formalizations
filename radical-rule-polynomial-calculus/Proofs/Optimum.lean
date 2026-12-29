module
public import Proofs.Upper
public import Proofs.Family

@[expose] public section
noncomputable section
namespace RadicalPC
open MvPolynomial
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {r : Bool} {D : ℕ} {P Q : MvPolynomial σ K}

def Bound (K : Type) [Field K] (d n : ℕ) :=
  ∀ (σ : Type) [Finite σ] (F : Set (MvPolynomial σ K)), F.Finite → Boolean F →
    Derives F true d 1 → Derives F false n 1

theorem monotone {n : ℕ} (h : Derives F r D P) (hd : D ≤ n) : Derives F r n P := by
  induction h with
  | input hf d => exact .input hf (d.trans hd)
  | zero => exact .zero
  | add _ _ h g => exact h.add g
  | scale c _ h => exact h.scale c
  | var i _ d h => exact h.var i (d.trans hd)
  | root e _ ih => exact .root e ih

theorem sound (h : Derives F r D P) (x : σ → K)
    (hx : ∀ Q ∈ F, Q.totalDegree ≤ D → eval x Q = 0) : eval x P = 0 := by
  induction h with
  | input hf d => exact hx _ hf d
  | zero => exact map_zero _
  | add _ _ a b => rw [map_add,a,b,add_zero]
  | scale c _ h => rw [← C_mul',map_mul,h,mul_zero]
  | var i _ _ h => rw [map_mul,h,zero_mul]
  | root _ _ h => rw [map_pow] at h; exact sq_eq_zero_iff.mp h

variable {d n : ℕ}

theorem baseline (hd : 2 ≤ d) (hb : Bound K d n) : d ≤ n := by
  by_contra! h
  let x : MvPolynomial Unit K := X ()
  let F : Set (MvPolynomial Unit K) := {x^2-x,x^d,x^d-1}
  have eq : (x^d).totalDegree = d := totalDegree_X_pow _ _
  have sub : (x^d-1).totalDegree = d := by
    rw [sub_eq_add_neg,totalDegree_add_eq_left_of_totalDegree_lt (by
      rw [totalDegree_neg,totalDegree_one,eq]; omega),eq]
  have h1 : Derives F true d (x^d) := .input (by simp [F]) eq.le
  have h2 : Derives F true d (x^d-1) := .input (by simp [F]) sub.le
  have out := hb Unit F (by simp [F]) (fun i => by cases i; simp [F,x])
    (by simpa using h1.sub h2)
  have he := sound out 0 (by
    intro Q hQ dq
    simp only [F,Set.mem_insert_iff,Set.mem_singleton_iff] at hQ
    rcases hQ with rfl|rfl|rfl
    · simp [x]
    · omega
    · omega)
  simp at he

theorem finite_family (K M J T : Type) [Field K] [Fintype M] [Fintype J] [Fintype T] :
    (family K M J T).Finite := by
  apply Set.Finite.subset ((Set.finite_range (fun x : M × J × T =>
    (X x ^ 2 - X x : MvPolynomial (M × J × T) K))).union
    ((Set.finite_range (fun i : M => blockSum K J T i ^ 2)).union
      (Set.finite_singleton ((∑ i : M,blockSum K J T i)-1))))
  intro P hp
  rcases hp with ⟨x,rfl⟩|⟨i,rfl⟩|rfl
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr (Or.inl ⟨_,rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem obstruction (hb : Bound K d n) {t : ℕ} (ht : 0 < t)
    (hd : 2*t ≤ d) (hn : 2*t ≤ D) (nd : n ≤ D) (hs : Safe K (D/t)) : False := by
  let M := Fin (2*(D/t))
  let J := Fin (2*D+1)
  let T := Fin t
  have room : Room K J T D := by
    constructor
    · simpa [T]
    · simp [T]; omega
    · simp only [Long,J,T,Fintype.card_fin]; split <;> omega
    · simpa [T]
  have h := hb _ _ (finite_family K M J T) bool_family (radical_family (by simpa [T]))
  exact lower room (by simpa [T]) (by simp [M,T]) (monotone h nd)

theorem unbounded [CharZero K] (hd : 2 ≤ d) : ¬Bound K d n := by
  intro h
  exact obstruction h (t := 1) (D := n+2) (by decide) hd (by omega) (by omega)
    (fun m hm _ => by exact_mod_cast hm.ne')

theorem optimal (p : ℕ) [Fact p.Prime] [CharP K p] (hd : 2 ≤ d) :
    Bound K d n ↔ max d (p * (d/2)) ≤ n := by
  constructor
  · intro hb
    have dn := baseline hd hb
    refine max_le dn ?_
    by_contra! h
    have ht : 0 < d/2 := by omega
    apply obstruction hb ht (Nat.mul_div_le d 2) ((Nat.mul_div_le d 2).trans dn) le_rfl
    intro m hm hu
    have hlt : m < p := by
      by_contra! he
      exact h.not_ge ((Nat.mul_le_mul_right _ he).trans ((Nat.le_div_iff_mul_le ht).mp hu))
    exact fun e => Nat.not_dvd_of_pos_of_lt hm hlt ((CharP.cast_eq_zero_iff K p _).mp e)
  intro h σ _ S _ bo proof
  exact monotone (simulate p bo proof) h

end RadicalPC
