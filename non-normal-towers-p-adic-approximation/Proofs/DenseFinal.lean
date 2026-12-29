module

public import Proofs.DenseTransport

/-! The cellular forms of Theorem 1 and the approximation statement of §3
for arbitrary dense maps into the compact group. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Cells

variable {U Γ E I J K : Type} [Group U] [Group Γ] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] {p : ℕ} [Fact p.Prime] [Finite J]
  {D : ℕ → Subgroup U} {N : ℕ → Subgroup E}
  (φ : Γ →* E) (dense : DenseRange φ)

omit [IsTopologicalGroup E] [CompactSpace E] in
lemma CompactEstimate.congr {D : ℕ → Subgroup E} {r : ℕ → ℕ} {a b : Subgroup E → ℕ}
    (h : CompactEstimate p D a r) (e : ∀ H, Open H → a H = b H) :
    CompactEstimate p D b r := by
  obtain ⟨x,bd,ht⟩ := h
  refine ⟨x,fun d m dv H ho sub => ?_,fun H hd => ?_⟩
  · rw [←e H ho]; exact bd _ _ dv H ho sub
  · simpa only [fun i => e _ (hd.2.1 i)] using ht H hd

omit [IsTopologicalGroup E] [CompactSpace E] in
lemma TestLimit.congr {a b : Subgroup E → ℕ}
    (h : TestLimit p a) (e : ∀ H, Open H → a H = b H) : TestLimit p b := by
  obtain ⟨x,ht⟩ := h
  exact ⟨x,fun T op test => by simpa only [fun i => e _ (op i)] using ht T op test⟩

include dense

section

variable (ι : U →* E) (inj : Function.Injective ι)
  (basis : Descending (fun i => (D i).map ι)) (f : Filtration p D)
include inj basis f

theorem dense_rat (W : Window Γ ℚ I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank ℚ (W.cohomology (H.comap φ))) (fun d => p^d) := by
  exact (cover_rat_proof ι inj basis f (W.push φ)).congr fun _ ho =>
    (W.transport φ dense ho).finrank_eq

theorem dense_prime {ℓ : ℕ} [Fact ℓ.Prime] (ne : ℓ ≠ p) (W : Window Γ (ZMod ℓ) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => finrank (ZMod ℓ) (W.cohomology (H.comap φ)))
      (fun d => orderOf (ℓ : ZMod (p^(d+1)))) := by
  exact (cover_prime_proof ι inj basis f ne (W.push φ)).congr fun _ ho =>
    (W.transport φ dense ho).finrank_eq

theorem dense_tor (W : Window Γ (integerAway p) I J K) :
    CompactEstimate p (fun i => (D i).map ι)
      (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology (H.comap φ))))
      (fun d => p^(d+1)) := by
  exact (cover_tor_proof ι inj basis f (W.push φ)).congr fun _ ho =>
    full_transport (p:=p) away_local (W.transport φ dense ho)

end

theorem test_dense_rat (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ ℚ I J K) :
    TestLimit p (fun H => finrank ℚ (W.cohomology (H.comap φ))) := by
  exact (cell_rat_test v fg (W.push φ)).congr fun _ ho => (W.transport φ dense ho).finrank_eq

theorem test_dense_fin {L : Type} [Field L] [Finite L]
    (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ L I J K)
    (co : (Nat.card L).Coprime p) (unit : IsUnit (p:L)) :
    TestLimit p (fun H => finrank L (W.cohomology (H.comap φ))) := by
  exact (cell_fin_test v fg (W.push φ) co unit).congr fun _ ho => (W.transport φ dense ho).finrank_eq

theorem test_dense_tor (v : VirtualBasis p N) (fg : DenseFG E) (W : Window Γ (integerAway p) I J K) :
    TestLimit p (fun H => Nat.card (Submodule.torsion (integerAway p) (W.cohomology (H.comap φ)))) := by
  exact (cell_tor_test v fg (W.push φ)).congr fun _ ho =>
    full_transport (p:=p) away_local (W.transport φ dense ho)

end NonNormalTower
