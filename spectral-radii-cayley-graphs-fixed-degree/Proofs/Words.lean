module
public import Proofs.Comparison
@[expose] public section
open Real Set Filter Topology
namespace SpectralRadii

abbrev Words := Bits → (l : ℕ) → Finset (Fin l → Fin 65)

noncomputable def counts (W : Words) (x : Bits) (l : ℕ) : ℝ := (W x l).card

/-- All words returning in the marked graph, with unused symbols omitted
if the alphabet has fewer than 65 letters. -/
structure Returns (W : Words) : Prop where
  empty : ∀ x, (W x 0).Nonempty
  stable : ∀ l x, ∀ᶠ u in 𝓝 x, W u l = W x l
  quotient : ∀ x y, x ≤ y → ∀ l, W x l ⊆ W y l

theorem Returns.walks {W : Words} (H : Returns W) : Walks (counts W) where
  empty x := by
    have h := Finset.card_le_univ (W x 0)
    simp at h
    have g := Finset.card_pos.mpr (H.empty x)
    simp [counts, show (W x 0).card = 1 by omega]
  nonneg x l := by unfold counts; positivity
  bound x l := by
    have h := Finset.card_le_univ (W x l)
    simp at h
    unfold counts
    exact_mod_cast h
  cont l := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_const_nhds.congr'
    exact (H.stable l x).mono fun u hu => by simp [counts,hu]
  mono x y h l := by
    unfold counts
    exact_mod_cast Finset.card_le_card (H.quotient x y h l)

def Forced (W : Words) (x y : Bits) (k : ℕ) : Prop :=
  ∀ l, ∃ p : Fin (65*k) → Finset (Fin l) → Fin l → Fin 65,
    ∀ w ∈ W y l \ W x l, ∃ i S, S.card = k ∧ ∀ j ∈ S, w j = p i S j

def Witnesses (W : Words) (x y : Bits) (k b : ℕ) : Prop :=
  ∃ f : (Fin b → Bool) → (Fin k → Fin 65), Function.Injective f ∧
    ∀ z, f z ∈ W y k \ W x k

theorem Returns.increments {W : Words} (H : Returns W) {x y : Bits} (h : x ≤ y) (l : ℕ) :
    counts W y l - counts W x l = ((W y l \ W x l).card : ℝ) := by
  rw [Finset.card_sdiff_of_subset (H.quotient x y h l),
    Nat.cast_sub (Finset.card_le_card (H.quotient x y h l))]
  rfl

theorem comparison {W : Words} (H : Returns W) {x y z : Bits}
    (hxy : x ≤ y) (hxz : x ≤ z) {n m b : ℕ}
    (hu : Forced W x y (4*n+4)) (hl : Witnesses W x z (4*m+4) b)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/1000)) :
    green (counts W) y t - green (counts W) x t ≤
      20000 * t^(4*n+4) * (11/10:ℝ)^(4*n) ∧
    (2:ℝ)^b * t^(4*m+4) ≤ green (counts W) z t - green (counts W) x t := by
  constructor
  · refine le_trans (sum_forced H.walks ht hxy ?_) (normalize_forced ht n)
    intro l
    obtain ⟨p,hp⟩ := hu l
    rw [H.increments hxy]
    exact_mod_cast count_forced _ p hp
  · apply sum_witnesses H.walks ht hxz
    rw [H.increments hxz]
    obtain ⟨f,hi,hf⟩ := hl
    have hc := Finset.card_le_card_of_injOn f (s := Finset.univ)
      (t := W z (4*m+4) \ W x (4*m+4)) (fun w _ => hf w) hi.injOn
    simp at hc
    exact_mod_cast hc

theorem base_le_child (u : Bits) (i : ℕ) (b c : Bool) :
    cut i u false ≤ cut (i+1) (Function.update u i b) c := by
  intro j
  by_cases hj : j < i
  · simp [cut,hj,Nat.lt_succ_of_lt hj,Function.update_of_ne hj.ne]
  · simp [cut,hj]

def Splits (W : Words) (d : ℝ) : Prop :=
  ∀ i u, ∃ n q : ℕ, 100 * log d ≤ n ∧ 8*q ≤ n+1 ∧
    Forced W (cut i u false) (firstChild i u) (4*n+4) ∧
    Witnesses W (cut i u false) (secondChild i u) (4*(n+1)+4) (n+1-2*q)

theorem interval_of_words {W : Words} {d c : ℝ} {B : ℝ → ℝ} {m : Bits → ℝ}
    (hd : 100000000 ≤ d) (H : Returns W) (split : Splits W d) (hc : 0 < c)
    (hb : ContinuousOn B (Window d)) (hmin : Minimum (counts W) d c B m) :
    range m = Icc (m (fun _ => false)) (m (fun _ => true)) ∧
      m (fun _ => false) < m (fun _ => true) := by
  have hd0 : 0 < d := by linarith
  have hs : 10000 ≤ √d := by
    rw [Real.le_sqrt (by norm_num) hd0.le]; linarith
  have hu : 10 / √d ≤ 1/1000 := by rw [div_le_iff₀ (by linarith : 0 < √d)]; linarith
  apply interval_of_gains hd0 (by norm_num : (0:ℝ) ≤ 20000) (by linarith) hu H.walks _ hc hb hmin
  intro i u
  obtain ⟨n,q,hn,hq,hf,hw⟩ := split i u
  refine ⟨n,q,hn,hq,fun t ht => ?_⟩
  exact comparison H (base_le_child u i true false) (base_le_child u i false true) hf hw
    ⟨le_trans (by positivity) ht.1,ht.2⟩

end SpectralRadii
