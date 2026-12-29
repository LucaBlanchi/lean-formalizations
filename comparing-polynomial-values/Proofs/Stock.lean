module

public import Proofs.Filler
public import Proofs.Semigroup
import Mathlib.Tactic.Ring

/-! Scale-independent control of the signed base and the high powers. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Finset

variable {N H s : ℕ}

/-- A signed formula and a band of positive formulas. -/
def Stock (N H s : ℕ) (x : ℤ) := (∃ r z, Easy s H r ∧ Easy s H z ∧ x = r-z) ∧
  ∀ i, N ≤ i → i ≤ 2*N → Easy s H (x^i-1)

structure Past (N H : ℕ) where
  time : ℕ
  x : ℤ
  ok : Stock N H time x

structure Future (N H : ℕ) where
  past : Past N H
  time : ℕ
  le : past.time ≤ time

lemma uniform_cushion (h : 0 < N) (H : ℕ) {q : ℕ} (hq : 0 < q) (r : ℤ) :
    ∃ v : Past N H → ℤ, (∀ i, i.x + v i + 1 ≡ r [ZMOD (q:ℤ)]) ∧ Cushion (cheap (Future.time (N:=N) (H:=H))) N
      (fun i => i.past.x) (fun i => v i.past) := by
  let S := cheap (Past.time (N:=N) (H:=H))
  let T := cheap (Future.time (N:=N) (H:=H))
  have lift (f : Past N H → ℤ) (hf : f ∈ S) : (fun i : Future N H => f i.past) ∈ T := by
    obtain ⟨K,hK⟩ := hf
    exact ⟨K,fun i => (hK i.past).mono i.le le_rfl⟩
  have hx : Difference S Past.x := by
    choose r z u v eq using fun i : Past N H => i.ok.1
    exact ⟨r,z,⟨H,u⟩,⟨H,v⟩,funext eq⟩
  have good (j : ℕ) (hj : N ≤ j) (h2 : j ≤ 2*N) : (Past.x : Past N H → ℤ)^j-1 ∈ S :=
    ⟨H,fun i => i.ok.2 _ hj h2⟩
  obtain ⟨v,hv⟩ := cushion_exists h hx good q
  let k (i : Past N H) := (r - i.x - v i - 1) % (q:ℤ)
  have cheap_bounded (f : Past N H → ℤ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ q) : f ∈ S := by
    refine ⟨q,fun i => ?_⟩
    have := hf i
    simpa [Int.toNat_of_nonneg this.1] using
      (Easy.nat (f i).toNat i.time).mono le_rfl (show (f i).toNat ≤ q by omega)
  have small (i : Past N H) : 0 ≤ k i ∧ k i ≤ q :=
    ⟨Int.emod_nonneg _ (by omega),(Int.emod_lt_of_pos _ (by omega)).le⟩
  have sm : (q:Past N H → ℤ)-k ∈ S := by
    apply cheap_bounded
    intro i
    simp only [Pi.sub_apply,Pi.natCast_apply]
    have := small i
    omega
  specialize hv k (cheap_bounded k small) sm
  refine ⟨v+k,?_,fun i hi => ?_,fun a ha j hj => ?_⟩
  · intro i
    rw [Int.modEq_iff_dvd]
    simp only [Pi.add_apply,k]
    exact ⟨(r-i.x-v i-1)/(q:ℤ),by linarith [Int.emod_add_mul_ediv (r-i.x-v i-1) (q:ℤ)]⟩
  · have := lift _ (hv.1 i hi)
    convert this using 1
  have := lift _ (hv.2 a ha j hj)
  convert this using 1

lemma eval_pos_mem {ι : Type} (time : ι → ℕ) {W : ℤ[X]} (h : Pos W) :
    (fun i => W.eval (tower (time i) : ℤ)) ∈ cheap time := by
  let T := cheap time
  let t (i : ι) := (tower (time i) : ℤ)
  have hc (z : ℤ) (hz : 0 ≤ z) : (fun _ : ι => z) ∈ T :=
    ⟨z.toNat,fun i => by simpa [Int.toNat_of_nonneg hz] using Easy.nat z.toNat (time i)⟩
  have sum : (∑ j ∈ range (W.natDegree+1), (fun _ : ι => W.coeff j) * t^j) ∈ T :=
    T.sum_mem fun j _ => T.mul_mem (hc _ (h j)) (T.pow_mem (stage_mem time) j)
  convert sum using 1
  funext i
  simp [Finset.sum_apply,eval_eq_sum_range,t]

lemma eval_signed {ι : Type} (time : ι → ℕ) (W : ℤ[X]) :
    Difference (cheap time) (fun i => W.eval (tower (time i) : ℤ)) := by
  let T := cheap time
  have hc (z : ℤ) : Difference T (fun _ : ι => z) := by
    refine ⟨fun _ => z.toNat,fun _ => (-z).toNat,⟨_,fun i => Easy.nat _ _⟩,
      ⟨_,fun i => Easy.nat _ _⟩,?_⟩
    funext i
    simp only [Pi.sub_apply]
    omega
  have rep (n : ℕ) : Difference T (fun i =>
      ∑ j ∈ range n, W.coeff j * (tower (time i):ℤ)^j) := by
    induction n with
    | zero => simpa using hc 0
    | succ n ih =>
      simp only [sum_range_succ]
      exact ih.add ((hc _).mul ((Difference.from_mem (stage_mem time)).pow _))
  simp_rw [eval_eq_sum_range]
  exact rep _

lemma high_eval {ι : Type} (time : ι → ℕ) {W : ℤ[X]} (h : Pos W) (u : W.coeff 0 = 1) :
    (fun i => W.eval (tower (time i) : ℤ)-1) ∈ cheap time := by
  have g : Pos (W-1) := by
    intro i
    rw [coeff_sub,coeff_one]
    split
    · subst i; simp [u]
    simpa using h i
  simpa using eval_pos_mem time g

def climb (x v : ℤ) (L : ℕ) (W : ℤ[X]) : ℤ[X] :=
  (C x + C v * X^L + (X^L)^2)*W

def value (x v : ℤ) (L : ℕ) (W : ℤ[X]) (t : ℕ) : ℤ :=
  (climb x v L W).eval (tower t : ℤ)

/-- Every update has a uniform overhead independent both of the previous
scales and of the values of the earlier individual powers. -/
lemma upgrade {W : ℤ[X]} (n : 0 < N) (H L : ℕ) (u : W.coeff 0 = 1)
    (good : ∀ a, N ≤ a → Pos (W^a)) {q : ℕ} (hq : 0 < q) (target : ℤ) :
    ∃ K : ℕ, ∀ s x, Stock N H s x → ∃ v : ℤ, 0 ≤ v ∧ x+v+1 ≡ target [ZMOD (q:ℤ)] ∧ ∀ t ≥ s,
      Stock N K t (value x v L W t) ∧
      ∀ a ≤ 2*N, Pos (W^a) → ∀ B, Easy s B (x^a-1) →
        Easy t (K+B+K+2) ((value x v L W t)^a-1) := by
  obtain ⟨v,hres,hv⟩ := uniform_cushion n H hq target
  let tm := Future.time (N:=N) (H:=H)
  let T := cheap tm
  let p (i : Future N H) := i.past.x
  let r (i : Future N H) := v i.past
  let y (i : Future N H) := (tower (tm i):ℤ)^L
  let z := p + r*y + y^2
  let w (i : Future N H) := W.eval (tower (tm i) : ℤ)
  have eq (i : Future N H) : value (p i) (r i) L W (tm i) = z i * w i := by
    simp [value,climb,z,y,w]
  have cy : y ∈ T := by
    convert T.pow_mem (stage_mem tm) L using 1
  have inc (a : ℕ) (ha : a ≤ 2*N) : z^a-p^a ∈ T := lift_increment hv cy ha
  have cw (a : ℕ) (ha : Pos (W^a)) : w^a-1 ∈ T := by
    have := high_eval tm ha (unit_pow u a)
    convert this using 1
    funext i; simp [w]
  have hd : Difference T p := by
    choose l k hl hk h using fun i : Future N H => i.past.ok.1
    exact ⟨l,k,⟨H,fun i => (hl i).mono i.le le_rfl⟩,⟨H,fun i => (hk i).mono i.le le_rfl⟩,
      funext h⟩
  have dz : Difference T z := (hd.add (.from_mem (T.mul_mem hv.mem cy))).add
    (.from_mem (T.pow_mem cy 2))
  obtain ⟨a,b,⟨Ba,ea⟩,⟨Bb,eb⟩,dab⟩ := dz.mul (eval_signed tm W)
  obtain ⟨B,hB⟩ := uniform_budget tm (range (2*N+1)) (fun j => z^j-p^j)
    (fun j hj => inc _ (by have := mem_range.mp hj; omega))
  classical
  obtain ⟨C,hC⟩ := uniform_budget tm ((range (2*N+1)).filter (fun j => Pos (W^j)))
    (fun j => w^j-1) (fun _ hj => cw _ (mem_filter.mp hj).2)
  let K := Ba+Bb+B+C+C+H+4
  refine ⟨K,?_⟩
  intro s x hs
  let j : Past N H := ⟨s,x,hs⟩
  have vn : 0 ≤ v j := by
    obtain ⟨M,e⟩ := hv.mem
    let i : Future N H := ⟨j,s,le_rfl⟩
    rcases e i with h|h
    · exact le_of_eq h.symm
    obtain ⟨a,ha,hold⟩ := tower_chain s
    obtain ⟨_,_,_,_,_,_,_,pos⟩ := h a _ ha (fun k hk => ⟨1+k,Nat.add_le_add_left hk _,hold _ hk⟩)
    exact pos.le
  refine ⟨v j,vn,hres j,?_⟩
  intro t ht
  let i : Future N H := ⟨j,t,ht⟩
  have upper (k : ℕ) (hk : k ≤ 2*N) (hw : Pos (W^k)) (U : ℕ) (e : Easy s U (x^k-1)) :
      Easy t (B+U+C+C+4) ((value x (v j) L W t)^k-1) := by
    have hi : Easy t B ((z i)^k-x^k) := by
      simpa only [Pi.sub_apply,Pi.pow_apply] using hB i k (mem_range.mpr (by omega))
    have hj : Easy t C ((w i)^k-1) := by
      simpa only [Pi.sub_apply,Pi.pow_apply,Pi.one_apply] using
        hC i k (mem_filter.mpr ⟨mem_range.mpr (by omega),hw⟩)
    have ez := hi.add (e.mono ht le_rfl)
    rw [sub_add_sub_cancel] at ez
    have ew := hj.add (Easy.one t 0)
    rw [sub_add_cancel] at ew
    have out := (ez.mul ew).add hj
    rw [show (z i ^ k - 1) * w i ^ k + (w i ^ k - 1) = (z i*w i)^k-1 by rw [mul_pow]; ring,
      ← eq i] at out
    exact out.mono le_rfl (by omega)
  refine ⟨⟨⟨a i,b i,(ea i).mono le_rfl (by unfold K; omega),
    (eb i).mono le_rfl (by unfold K; omega),?_⟩,?_⟩,?_⟩
  · have hh := congrFun dab i
    simp only [Pi.mul_apply,Pi.sub_apply] at hh
    exact (eq i).trans hh
  · intro k nk kh
    exact (upper k kh (good _ nk) H (hs.2 _ nk kh)).mono le_rfl (by unfold K; omega)
  intro k kh hw U e
  exact (upper k kh hw U e).mono le_rfl (by unfold K; omega)

end PolyPowers
