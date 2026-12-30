module
public import Proofs.Bands.Cone

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {K : Type*} [Group K] {C : Set (K × ℝ)} {x y : K} {a b : ℝ}

def Named (C : Set (K × ℝ)) (x : K) := (∃ a, (x,a) ∈ C) ∧ (∃ a, (x⁻¹,a) ∈ C)
structure Exact (C : Set (K × ℝ)) (x : K) (a : ℝ) : Prop where
  lower : (x,a) ∈ C
  upper : (x⁻¹,-a) ∈ C

lemma Exact.mul (h : Sound C) (e : Exact C x a) (f : Exact C y b) :
    Exact C (x*y) (a+b) :=
  ⟨h.mul e.lower f.lower,by rw [mul_inv_rev,neg_add_rev];exact h.mul f.upper e.upper⟩
lemma Exact.inv (e : Exact C x a) : Exact C x⁻¹ (-a) :=
  ⟨e.upper,by rw [inv_inv,neg_neg];exact e.lower⟩
lemma Exact.npow (h : Sound C) (e : Exact C x a) (n : ℕ) :
    Exact C (x^n) (n*a) :=
  ⟨h.pow e.lower n,by rw [← inv_pow,← mul_neg];exact h.pow e.upper n⟩
lemma Exact.zpow (h : Sound C) (e : Exact C x a) (n : ℤ) :
    Exact C (x^n) (n*a) := by
  cases n with
  | ofNat n => simpa using e.npow h n
  | negSucc n => simpa [zpow_negSucc,add_mul,add_comm] using (e.npow h (n+1)).inv
lemma Exact.conj (h : Sound C) (e : Exact C x a) (g : K) :
    Exact C (g*x*g⁻¹) a := ⟨h.cj e.lower g,by simpa [mul_assoc] using h.cj e.upper g⟩
lemma Exact.unique (h : Sound C) (e : Exact C x a) (f : Exact C x b) : a = b := by
  linarith [h.pair e.lower f.upper,h.pair f.lower e.upper]

lemma price (h : Maximal Sound C) (e : Named C x) : ∃ a, Exact C x a := by
  let L : Set ℝ := {a | (x,a) ∈ C}
  let U : Set ℝ := {b | (x⁻¹,b) ∈ C}
  have nl : L.Nonempty := e.1
  have nu : U.Nonempty := e.2
  have le (r : ℝ) (hr : r ∈ L) (s : ℝ) (hs : s ∈ U) : r+s ≤ 0 := h.1.pair hr hs
  have bu : BddAbove U := by
    obtain ⟨r,hr⟩ := nl
    exact ⟨-r,fun s hs => by linarith [le r hr s hs]⟩
  have bl : BddAbove L := by
    obtain ⟨s,hs⟩ := nu
    exact ⟨-s,fun r hr => by linarith [le r hr s hs]⟩
  have eq : sSup U = -sSup L := by
    apply le_antisymm
    · apply csSup_le nu
      intro s hs
      have hn : sSup L ≤ -s := csSup_le nl (fun r hr => by linarith [le r hr s hs])
      linarith
    by_contra! hu
    obtain ⟨s,hs,hb⟩ := exists_between hu
    rcases total h x (-s) with t|t
    · linarith [le_csSup bl (show -s ∈ L from t)]
    rw [neg_neg] at t
    linarith [le_csSup bu (show s ∈ U from t)]
  have closed (g : K) (S : Set ℝ) (hn : S.Nonempty) (hx : ∀ a ∈ S, (g,a) ∈ C) :
      (g,sSup S) ∈ C := by
    by_contra H
    obtain ⟨n,b,hp,bh,r⟩ := rejects h H
    have pos : 0 < (n:ℝ) := by exact_mod_cast hp
    have hh : sSup S ≤ -b/n := csSup_le hn fun s hs =>
      (le_div_iff₀ pos).mpr (by linarith [h.1.pair (h.1.pow (hx s hs) n) bh])
    linarith [(le_div_iff₀ pos).mp hh]
  exact ⟨sSup L,closed x L nl (fun _ a => a),by rw [← eq];exact closed x⁻¹ U nu (fun _ a => a)⟩

lemma bound_price (h : Sound C) (e : Exact C x a) (f : Exact C y b) {g : K} {c d : ℝ}
    (l : Exact C g c) (u : (x*y*g⁻¹,-d) ∈ C) (v : ((x*y*g⁻¹)⁻¹,-d) ∈ C) :
    |a+b-c| ≤ d := by
  have t := (e.mul h f).mul h l.inv
  rw [abs_le]
  constructor <;> linarith [h.pair u t.upper,h.pair t.lower v]

end DiagonalAmalgam.Bands
