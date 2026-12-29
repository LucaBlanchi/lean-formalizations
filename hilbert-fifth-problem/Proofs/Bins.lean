module
public import Proofs.Sperner
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace Gleason.Grid
open Classical Metric Set Topology
variable {N k n i D m : ℕ} {S : A} {x : V}
abbrev Space (d : ℕ) := Fin d → ℝ

theorem separate (f : Space D → Space m) {K : Set (Space D)} (k : IsCompact K)
    (h : ContinuousOn f K) (j : InjOn f K) {r : ℝ} (p : 0 < r) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ δ → dist x y < r := by
  let T := (K ×ˢ K) ∩ {z | r ≤ dist z.1 z.2}
  have c : IsCompact T := (k.prod k).inter_right (isClosed_le continuous_const
    (continuous_fst.dist continuous_snd))
  let g := fun z : Space D × Space D => dist (f z.1) (f z.2)
  have a : ContinuousOn g T := by
    have d : ContinuousOn (f ∘ Prod.fst) T := h.comp continuous_fst.continuousOn (fun _ hz => hz.1.1)
    have b : ContinuousOn (f ∘ Prod.snd) T := h.comp continuous_snd.continuousOn (fun _ hz => hz.1.2)
    exact fun z hz => (d z hz).tendsto.dist (b z hz).tendsto
  by_cases e : T.Nonempty
  · obtain ⟨z,hz,b⟩ := c.exists_isMinOn e a
    have q : 0 < g z := dist_pos.mpr fun eq => by
      have u : r ≤ dist z.1 z.2 := hz.2
      rw [j hz.1.1 hz.1.2 eq,dist_self] at u; exact p.not_ge u
    refine ⟨g z /2,by positivity,fun x hx y hy d => ?_⟩
    by_contra! w
    exact (half_lt_self q).not_ge ((b (show (x,y) ∈ T from ⟨⟨hx,hy⟩,w⟩)).trans d)
  refine ⟨1,one_pos,fun x hx y hy _ => ?_⟩
  exact lt_of_not_ge fun t => e ⟨(x,y),⟨hx,hy⟩,t⟩

def bin (δ : ℝ) (x : Space m) : Fin m → ℤ := fun i => ⌊x i/δ⌋

theorem palette (a : Fin m → ℤ) :
    ∃ c : Fin (m+1), ∀ i, (a i - c.val) % ((m:ℤ)+1) ≠ 0 := by
  let M := (m:ℤ)+1
  have pos : 0 < M := by unfold M;omega
  let f (i : Fin m) : Fin (m+1) :=
    ⟨(a i % M).toNat,by have := Int.emod_lt_of_pos (a i) pos; unfold M at *;omega⟩
  by_contra! h
  have sur : Function.Surjective f := by
    intro c
    obtain ⟨i,hi⟩ := h c
    have e : a i % M = (c.val:ℤ) % M := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hi
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ (c.val:ℤ)) (by unfold M;omega : (c.val:ℤ) < M)] at e
    exact ⟨i,Fin.ext (by simp [f,e])⟩
  have hh := Fintype.card_le_of_surjective f sur
  simp at hh

def phase (δ : ℝ) (x : Space m) := (palette (bin δ x)).choose
def snap (M z : ℤ) := z-z%M
def label (δ : ℝ) (x : Space m) : Fin (m+1) × (Fin m → ℤ) :=
  (phase δ x, fun i => snap (m+1) (bin δ x i - (phase δ x).val))

theorem snap_equal {M a b : ℤ} (h : 0 < M) (l : a < b+2) (u : b < a+2)
    (x : a%M ≠ 0) (y : b%M ≠ 0) : snap M a = snap M b := by
  have dvd (z : ℤ) : M ∣ snap M z := by
    unfold snap
    rw [Int.emod_def]
    exact ⟨_,by rw [sub_sub_cancel]⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub (dvd a) (dvd b))
  have ha := Int.emod_nonneg a h.ne'
  have hb := Int.emod_nonneg b h.ne'
  have hc := Int.emod_lt_of_pos a h
  have hd := Int.emod_lt_of_pos b h
  unfold snap
  omega

theorem close_phase {δ : ℝ} (p : 0 < δ) {x y : Space m}
    (b : dist x y < δ) (e : phase δ x = phase δ y) : label δ x = label δ y := by
  apply Prod.ext e
  funext i
  have a := (dist_le_pi_dist x y i).trans_lt b
  rw [Real.dist_eq,abs_lt] at a
  have c : -1 < (x i-y i)/δ := (lt_div_iff₀ p).mpr (by linarith)
  have d : (x i-y i)/δ < 1 := (div_lt_iff₀ p).mpr (by linarith)
  rw [sub_div] at c d
  have z := Int.floor_le (x i/δ)
  have w := Int.lt_floor_add_one (x i/δ)
  have u := Int.floor_le (y i/δ)
  have v := Int.lt_floor_add_one (y i/δ)
  have g : bin δ x i < bin δ y i + 2 := by unfold bin; exact_mod_cast
    (show (⌊x i/δ⌋ : ℝ) < (⌊y i/δ⌋ : ℝ) + 2 by linarith)
  have l : bin δ y i < bin δ x i + 2 := by unfold bin; exact_mod_cast
    (show (⌊y i/δ⌋ : ℝ) < (⌊x i/δ⌋ : ℝ) + 2 by linarith)
  have hx := (palette (bin δ x)).choose_spec i
  have hy := (palette (bin δ y)).choose_spec i
  apply snap_equal (by positivity) _ _ hx hy <;> unfold phase at e <;> omega

theorem label_small {δ : ℝ} (p : 0 < δ) {x y : Space m}
    (e : label δ x = label δ y) : dist x y ≤ (m+1:ℝ)*δ := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ (m+1:ℝ)*δ)).mpr
  intro i
  have c : phase δ x=phase δ y := congrArg Prod.fst e
  have t := congrFun (congrArg Prod.snd e) i
  dsimp only [label] at t
  rw [c] at t
  have close (a b k : ℤ) (h : snap (m+1) (a-k)=snap (m+1) (b-k)) :
      a ≤ b + (m:ℤ) := by
    have ha := Int.emod_lt_of_pos (a-k) (by omega : (0:ℤ)<m+1)
    have hb := Int.emod_nonneg (b-k) (by omega : (m:ℤ)+1≠0)
    unfold snap at h;omega
  have l : (⌊x i/δ⌋ : ℝ) ≤ (⌊y i/δ⌋ : ℝ) + m := by
    exact_mod_cast (show ⌊x i/δ⌋ ≤ ⌊y i/δ⌋ + (m:ℤ) from close _ _ _ t)
  have u : (⌊y i/δ⌋ : ℝ) ≤ (⌊x i/δ⌋ : ℝ) + m := by
    exact_mod_cast (show ⌊y i/δ⌋ ≤ ⌊x i/δ⌋ + (m:ℤ) from close _ _ _ t.symm)
  rw [Real.dist_eq,abs_le]
  have z := Int.floor_le (x i/δ)
  have w := Int.lt_floor_add_one (x i/δ)
  have a := Int.floor_le (y i/δ)
  have b := Int.lt_floor_add_one (y i/δ)
  constructor
  · have := (lt_div_iff₀ p).mp (show -(m+1:ℝ) < (x i-y i)/δ by rw [sub_div];linarith)
    linarith
  · apply (div_le_iff₀ p).mp
    rw [sub_div];linarith

end Gleason.Grid
