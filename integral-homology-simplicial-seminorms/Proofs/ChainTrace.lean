module

public import Proofs.Selectors
public import Proofs.IntegralBar

@[expose] public section

namespace ZeroSeminorm.Cut

open Filter Digits
open scoped Classical
noncomputable section

variable {E H G R : Type} [Group H] [Group G] [CommRing R] {n : ℕ}

abbrev Map (R E H : Type) [CommRing R] := ∀ n : ℕ, Chains R H n →ₗ[R] Chains R E n

def Natural [Group E] (T : Map R E H) :=
  ∀ n x, T n (lower H R n x) = lower E R n (T (n+1) x)

def Quiet (S : Subgroup H) (T : Map R E H) :=
  ∀ n, ∀ t : Fin (n+1) → H, (∀ i, (t 0)⁻¹*t i ∈ S) → T n (simplex R t) = 0

namespace Derivative

variable {e : H →* G} {S : Subgroup H} (d : Derivative e S)

def read (r : G) (t : Fin n → G) : Fin n → H := fun i => d.select (r⁻¹*t i)

def localValue (T : Map R E H) (t : Fin (n+1) → G) (r : G) := T n (simplex R (d.read r t))

theorem local_congr (T : Map R E H) (t : Fin (n+1) → G) {r s : G}
    (h : (↑r : G ⧸ e.range) = ↑s) : d.localValue T t r = d.localValue T t s := by
  obtain ⟨a,ha⟩ := QuotientGroup.eq.mp h
  have he : d.read r t = fun i => a*d.read s t i := by
    funext i
    rw [read,read,← d.select_mul,ha, mul_assoc, mul_inv_cancel_left]
  rw [localValue,localValue,he,simplex_inv]

def trace (T : Map R E H) (t : Fin (n+1) → G) :=
  ∑ᶠ c : G ⧸ e.range, d.localValue T t c.out

theorem trace_inv (T : Map R E H) (t : Fin (n+1) → G) (a : G) :
    d.trace T (fun i => a*t i) = d.trace T t := by
  symm
  apply finsum_eq_of_bijective (MulAction.toPerm a) (MulAction.toPerm a).bijective
  intro c
  have he : d.read c.out t = d.read (a*c.out) (fun i => a*t i) := by
    funext i
    simp [read,mul_assoc]
  refine Eq.trans (congrArg (fun u => T n (simplex R u)) he) ?_
  apply d.local_congr
  rw [QuotientGroup.out_eq']
  change a • (↑c.out : G ⧸ e.range) = _
  rw [QuotientGroup.out_eq']
  rfl

def lift (T : Map R E H) : Map R E G :=
  fun _ => Finsupp.linearCombination R (fun x => d.trace T (Bar.unitTuple x))

theorem lift_simplex (T : Map R E H) (t : Fin (n+1) → G) :
    d.lift T n (simplex R t) = d.trace T t := by
  rw [lift,simplex,Finsupp.linearCombination_single,one_smul,normTuple_eq,trace_inv]

theorem local_zero {T : Map R E H} (q : Quiet S T) (t : Fin (n+1) → G)
    {c : G ⧸ e.range} (h : ∀ i, ∀ z : G, (↑z : G ⧸ e.range) = c → d.D (t i) z = 0) :
    d.localValue T t c.out = 0 := by
  apply q
  intro i
  apply d.same
  intro z hz
  have he : (↑(c.out*z) : G ⧸ e.range) = c := by
    refine Eq.trans ?_ (QuotientGroup.out_eq' c)
    rw [eq_comm,QuotientGroup.eq,inv_mul_cancel_left]
    exact hz
  rw [d.cocycle,d.cocycle,inv_inv,h _ _ he,h _ _ he]

theorem restrict {T : Map R E H} (q : Quiet S T) (t : Fin (n+1) → H) :
    d.lift T n (simplex R (e ∘ t)) = T n (simplex R t) := by
  rw [lift_simplex,trace,finsum_eq_single _ (↑(1:G) : G ⧸ e.range)]
  · rw [d.local_congr _ _ (QuotientGroup.out_eq' _)]
    have he : d.read 1 (e ∘ t) = t := by funext i; simp [read,select_e]
    rw [localValue,he]
  · intro c hc
    apply d.local_zero q
    intro i z hz
    have hn : (1:G)⁻¹*z ∉ e.range := fun he => hc (hz.symm.trans (QuotientGroup.eq.mpr he).symm)
    simpa using (d.untouched hn (t i)).trans (d.unit z)

theorem lift_natural [Group E] {T : Map R E H} (h : Natural T) (q : Quiet S T) :
    Natural (d.lift T) := by
  intro n
  suffices hh : (d.lift T n).comp (lower G R n) = (lower E R n).comp (d.lift T (n+1)) from
    LinearMap.congr_fun hh
  apply on_simplex
  intro t
  let W (c : G ⧸ e.range) := ∀ i, ∀ z : G, (↑z : G ⧸ e.range) = c → d.D (t i) z = 0
  have hw : ∀ᶠ c in cofinite, W c := eventually_all.mpr fun i => d.finite (t i)
  let s := (mem_cofinite.mp hw).toFinset
  have hs (c : G ⧸ e.range) (hc : c ∉ s) : W c := by
    simpa [s] using hc
  have hs' {k} (p : Fin (k+1) → Fin (n+2)) :
      d.lift T k (simplex R (t ∘ p)) = ∑ c ∈ s, d.localValue T (t ∘ p) c.out := by
    rw [lift_simplex,trace]
    apply finsum_eq_sum_of_support_subset
    intro c hc
    by_contra hn
    exact hc (d.local_zero q _ (fun j => hs c hn (p j)))
  have hr := hs' (k:=n+1) id
  simp only [Function.comp_id] at hr
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hr,lower_simplex,map_sum,map_sum]
  simp only [map_smul,hs',localValue,← h n,Finset.smul_sum,lower_simplex,map_sum]
  rw [Finset.sum_comm]
  rfl

end Derivative
end
end ZeroSeminorm.Cut
