module

public import Proofs.Geo.Precisions
public import Proofs.Geo.Palette

/-! Eventual constancy at any fixed coefficient precision. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma repeat_table [Fintype ι] {P : ℕ → ι → Prop}
    (h : ∀ n : ℕ, ∃ a ≥ n, ∃ i, P a i) :
    ∃ i a b, a < b ∧ P a i ∧ P b i := by
  by_contra! e
  have q (i : ι) : ∃ t : ℕ, ∀ b : ℕ, P b i → b ≤ t := by
    by_cases v : ∃ a, P a i
    · obtain ⟨a,u⟩ := v
      exact ⟨a,fun b hb => le_of_not_gt fun f => e i a b f u hb⟩
    exact ⟨0,fun b hb => (v ⟨b,hb⟩).elim⟩
  choose t u using q
  obtain ⟨a,g,i,f⟩ := h (univ.sup t + 1)
  exact (not_lt_of_ge ((u i a f).trans (le_sup (mem_univ i)))) g

lemma min_frequent (f : ℕ → ℕ) (u : ∃ t : ℕ, ∀ a : ℕ, 0 < a → f a ≤ t)
    (h : ∀ t : ℕ, (∀ n : ℕ, ∃ a ≥ n, f a ≤ t) → ∃ n : ℕ, ∀ a ≥ n, f a ≤ t) :
    ∃ t n : ℕ, ∀ a ≥ n, f a = t := by
  have g : ∃ t : ℕ, ∀ n : ℕ, ∃ a ≥ n, f a ≤ t := by
    obtain ⟨t,v⟩ := u
    exact ⟨t,fun n => ⟨n+1,Nat.le_succ _,v _ (Nat.succ_pos _)⟩⟩
  let t := Nat.find g
  obtain ⟨b,w⟩ := h t (Nat.find_spec g)
  have e : ∃ m : ℕ, ∀ a ≥ m, t ≤ f a := by
    by_contra! j
    have z := j 0
    obtain ⟨_,_,u⟩ := z
    have d : t-1 < t := by omega
    exact Nat.find_min g d fun n => by
      obtain ⟨a,r,s⟩ := j n
      exact ⟨a,r,by omega⟩
  obtain ⟨m,q⟩ := e
  exact ⟨t,max b m,fun a v => le_antisymm (w _ (le_of_max_le_left v))
    (q _ (le_of_max_le_right v))⟩

lemma tariff_stable (p k : ℕ) [Fact p.Prime] (hb : 0 < b) (F : Tariff (ZMod (p^b))) :
    ∃ t n : ℕ, ∀ a ≥ n, tariffVolume F.pay (p^a) k = t := by
  apply min_frequent (fun a => tariffVolume F.pay (p^a) k)
  · refine ⟨ceilingCost p b k * univ.sup F.pay,fun a ha => ?_⟩
    obtain ⟨z,g,q⟩ := sv_min (ZMod (p^b)) (p^a) k
    exact (tariff_le F.pay g).trans ((F.high z fun x => le_sup (mem_univ x)).trans
      (Nat.mul_le_mul_right _ (q.le.trans (sv_bound p k ha hb))))
  intro n h
  have e : ∀ t : ℕ, ∃ a ≥ t, ∃ T, Recorded p k n F a T := by
    intro t
    obtain ⟨a,u,j⟩ := h (t+1)
    exact ⟨a,by omega,record (finite p hb) F (by omega) j⟩
  let : Fintype (Table (Slots n k)) := Fintype.ofFinite _
  obtain ⟨_,a,b,v,w,x⟩ := repeat_table e
  exact ⟨b,fun _ f => reproduce (finite p hb) F w x v f⟩

lemma both_stable (p k : ℕ) [Fact p.Prime] (hb : 0 < b) :
    ∃ t : ℕ, ∃ q : ℝ, ∃ n : ℕ, ∀ a ≥ n,
      sv (ZMod (p^b)) (p^a) k = t ∧ quotientVolume p b (p^a) k = q := by
  obtain ⟨t,m,h⟩ := tariff_stable p k hb (counting _)
  obtain ⟨u,n,g⟩ := tariff_stable p k hb (quotientFee p b)
  refine ⟨t,(u:ℝ)/(p:ℝ)^(b-1),max m n,fun a e => ⟨?_,?_⟩⟩
  · rw [←counting_volume,h a (le_of_max_le_left e)]
  · unfold quotientVolume
    rw [←g a (le_of_max_le_right e)]
    rfl

end CyclicBar.Geo
