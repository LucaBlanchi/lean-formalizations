module

public import Proofs.Cost.Records
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A single free ultrafilter selects all limiting register positions.
At bounded excess the natural logarithmic scales are dyadic multiples
of logarithms of positive integers. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology Set

abbrev F : Filter ℕ := (hyperfilter ℕ).toFilter

abbrev Seq := ℕ → ℕ
abbrev Lim (v : ℕ → ℝ) (x : ℝ) := Tendsto v F (𝓝 x)
abbrev Large (s : Seq) := Tendsto s F atTop

lemma eventually_or {P Q : ℕ → Prop} (h : ∀ᶠ n in F, P n ∨ Q n) :
    (∀ᶠ n in F, P n) ∨ ∀ᶠ n in F, Q n := Ultrafilter.eventually_or.mp h

lemma split_event (P : ℕ → Prop) : (∀ᶠ n in F, P n) ∨ ∀ᶠ n in F, ¬ P n :=
  eventually_or (Eventually.of_forall fun _ => Classical.em _)

lemma finite_pick {α : Type} {s : Set α} (hs : s.Finite) {P : α → ℕ → Prop}
    (h : ∀ᶠ n in F, ∃ a ∈ s, P a n) : ∃ a ∈ s, ∀ᶠ n in F, P a n :=
  (Ultrafilter.eventually_exists_mem_iff hs).mp h

lemma stable_value {s : Seq} {K : ℕ} (h : ∀ᶠ n in F, s n ≤ K) :
    ∃ k : ℕ, ∀ᶠ n in F, s n = k := by
  obtain ⟨k,_,e⟩ := finite_pick (finite_Iic K)
    (P:=fun k n => s n = k) (h.mono fun n hn => ⟨s n,hn,rfl⟩)
  exact ⟨k,e⟩

lemma dichotomy (s : Seq) : (∃ k : ℕ, ∀ᶠ n in F, s n = k) ∨ Large s := by
  by_cases e : ∃ K : ℕ, ∀ᶠ n in F, s n ≤ K
  · obtain ⟨K,h⟩ := e
    exact .inl (stable_value h)
  right
  refine tendsto_atTop.2 fun k => ?_
  exact ((split_event (fun n => s n ≤ k)).resolve_left (fun h => e ⟨k,h⟩)).mono (fun _ h => by omega)

lemma finite_offset {s t : Seq} (l : ∀ᶠ n in F, s n ≤ t n) :
    (∃ k : ℕ, ∀ᶠ n in F, t n = s n + k) ∨ Large (fun n => t n-s n) := by
  rcases dichotomy (fun n => t n - s n) with ⟨k,e⟩|h
  · exact .inl ⟨k,(l.and e).mono fun n ⟨a,b⟩ => by omega⟩
  exact .inr h

def DyadicLog (x : ℝ) : Prop := ∃ m k : ℕ, 0 < m ∧ x = lg m / 2^k

lemma log_zero : DyadicLog 0 := ⟨1,0,by decide,by simp⟩

lemma DyadicLog.shift {x : ℝ} (h : DyadicLog x) (l : ℕ) : DyadicLog (x/2^l) := by
  obtain ⟨m,k,p,rfl⟩ := h
  exact ⟨m,k+l,p,by rw [pow_add,div_div]⟩

lemma DyadicLog.scale {x : ℝ} (h : DyadicLog x) (l : ℕ) : DyadicLog (x*2^l) := by
  obtain ⟨m,k,p,rfl⟩ := h
  refine ⟨m^(2^l),k,by positivity,?_⟩
  rw [lg_pow,Nat.cast_pow,Nat.cast_ofNat];ring

lemma DyadicLog.add {x y : ℝ} (h : DyadicLog x) (g : DyadicLog y) : DyadicLog (x+y) := by
  obtain ⟨m,k,p,rfl⟩ := h
  obtain ⟨n,l,q,rfl⟩ := g
  refine ⟨m^(2^l)*n^(2^k),k+l,by positivity,?_⟩
  rw [lg_prod (by positivity) (by positivity),lg_pow,lg_pow,pow_add]
  push_cast
  field_simp

lemma tiny {s : Seq} (h : Large s) : Lim (fun n => 1/(2:ℝ)^s n) 0 :=
  vanishing tendsto_const_nhds h

lemma small_squeeze {s : Seq} {x : ℕ → ℝ} (h : Large s)
    (a : ∀ᶠ n in F, 0 ≤ x n) (b : ∀ᶠ n in F, x n ≤ 1 / 2^s n) : Lim x 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tiny h) a b

def Classified (x : ℕ → ℝ) : Prop := ∃ c, DyadicLog c ∧ Lim x c

lemma Classified.congr {x y : ℕ → ℝ} (h : Classified x) (e : x =ᶠ[F] y) : Classified y := by
  obtain ⟨c,hc,l⟩ := h
  exact ⟨c,hc,l.congr' e⟩

lemma Classified.add {x y : ℕ → ℝ} (h : Classified x) (g : Classified y) :
    Classified (fun n => x n+y n) := by
  obtain ⟨c,hc,l⟩ := h
  obtain ⟨d,hd,m⟩ := g
  exact ⟨_,hc.add hd,l.add m⟩

lemma Classified.shift {x : ℕ → ℝ} (h : Classified x) (k : ℕ) :
    Classified (fun n => x n/2^k) := by
  obtain ⟨c,hc,l⟩ := h
  exact ⟨_,hc.shift k,l.div_const _⟩

lemma Classified.zero : Classified (fun _ => 0) := ⟨0,log_zero,tendsto_const_nhds⟩

def zoom (x i q : Seq) (n : ℕ) := lg (x n) / 2^i n * 2^q n

def Controlled (x i q : Seq) :=
  ∀ C : ℝ, (∀ᶠ n in F, zoom x i q n ≤ C) → Classified (zoom x i q)

lemma zoom_shift (x i q : Seq) (n k : ℕ) :
    zoom x (fun j => i j+k) q n = zoom x i q n / 2^k := by
  unfold zoom
  rw [pow_add]
  field_simp

lemma zoom_le {x i q : Seq} {n : ℕ} (h : 0 < x n) : 0 ≤ zoom x i q n :=
  mul_nonneg (div_nonneg (lg_nonneg h) (by positivity)) (by positivity)

lemma Controlled.shift {x i j q : Seq} (h : Controlled x i q) (k : ℕ)
    (e : ∀ᶠ n in F, j n = i n + k) : Controlled x j q := by
  intro C hc
  have eq : ∀ᶠ n in F, zoom x i q n / 2^k = zoom x j q n := by
    filter_upwards [e] with n hn
    rw [←zoom_shift]
    unfold zoom;rw [hn]
  refine ((h (C*2^k) ?_).shift k).congr eq
  filter_upwards [hc,eq] with n a b
  exact (div_le_iff₀ (by positivity)).mp (b.trans_le a)

end AMC.Stabilize
