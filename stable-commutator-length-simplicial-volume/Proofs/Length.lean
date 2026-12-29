module
public import Proofs.Fragment
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Rot
open Function Classical Set

open scoped commutatorElement

variable {G K : Type} [Group G] [Group K] {n m : ℕ} {f g : G}

def Cost : ℕ → G → Prop
  | 0, f => f = 1
  | n+1, f => ∃ a b g : G, ⁅a,b⁆ * g = f ∧ Cost n g

theorem single (a b : G) : Cost 1 ⁅a,b⁆ :=
  ⟨a,b,1,mul_one _,rfl⟩

theorem Cost.add (h : Cost n f) (k : Cost m g) : Cost (n+m) (f*g) := by
  induction n generalizing f with
  | zero => rw [show f = 1 from h,one_mul,zero_add];exact k
  | succ n ih =>
    obtain ⟨a,b,c,rfl,hc⟩ := h
    rw [Nat.succ_add,mul_assoc]
    exact ⟨a,b,_,rfl,ih hc⟩

theorem Cost.map (h : Cost n f) (p : G →* K) : Cost n (p f) := by
  induction n generalizing f with
  | zero => rw [show f = 1 from h,map_one];rfl
  | succ n ih =>
    obtain ⟨a,b,c,rfl,hc⟩ := h
    exact ⟨p a,p b,_,by simp [commutatorElement_def],ih hc⟩

theorem Cost.conj (h : Cost n f) (a : G) : Cost n (a*f*a⁻¹) :=
  h.map (MulAut.conj a).toMonoidHom

def sclSet (f : G) : Set ℝ := {r | ∃ n k : ℕ, 0 < n ∧ Cost k (f^n) ∧ r=k/(n:ℝ)}

def scl (f : G) : ℝ := sInf (sclSet f)

theorem sandwich {r : ℝ}
    (lo : ∀ n k : ℕ, Cost k (f^n) → n*r ≤ k)
    (hi : ∀ n : ℕ, ∃ k : ℕ, Cost k (f^n) ∧ k ≤ n*r+5) : scl f = r := by
  have lb : r ∈ lowerBounds (sclSet f) := by
    rintro _ ⟨n,k,hn,h,rfl⟩
    rw [le_div_iff₀ (by exact_mod_cast hn),mul_comm]
    exact lo _ _ h
  obtain ⟨k,hk,_⟩ := hi 1
  have ne : (sclSet f).Nonempty := ⟨_,1,k,by decide,hk,rfl⟩
  refine le_antisymm ?_ (le_csInf ne lb)
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (5/(scl f - r))
  change r < scl f at h
  have hs := sub_pos.mpr h
  have hn' : 0 < n := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 5/(scl f-r)) hn
  obtain ⟨j,hj,hj'⟩ := hi n
  have he : scl f ≤ (j:ℝ)/n := csInf_le ⟨r,lb⟩ ⟨n,j,hn',hj,rfl⟩
  have h1 := (le_div_iff₀ (by exact_mod_cast hn')).mp he
  have h2 := (div_lt_iff₀ hs).mp hn
  nlinarith

theorem distortion (f : U) (x y : ℝ) :
    act f x - act f y < x-y+1 := by
  have h := (inc f).monotone (show x ≤ y+↑⌈x-y⌉ by linarith [Int.le_ceil (x-y)])
  rw [act_add] at h
  linarith [Int.ceil_lt_add_one (x-y)]

theorem move_right (a b : U) (x : ℝ) : act ⁅a,b⁆ x - x < 2 := by
  let y := act b⁻¹ x
  let z := act a⁻¹ y
  have h := distortion b z y
  have k := distortion a (act b z) z
  have hy : act b y = x := act_inv _ _
  have hz : act a z = y := act_inv _ _
  change act a (act b z) - x < 2
  linarith

theorem move (a b : U) (x : ℝ) : |act ⁅a,b⁆ x - x| ≤ 2 := by
  have h := move_right b a (act ⁅a,b⁆ x)
  rw [show ⁅b,a⁆ = ⁅a,b⁆⁻¹ by simp only [commutatorElement_def];group,inv_act] at h
  rw [abs_le]
  exact ⟨by linarith,(move_right a b x).le⟩

theorem cost_lower {f : U} (h : Cost n f) (x : ℝ) :
    |act f x-x| ≤ 2*n := by
  induction n generalizing f with
  | zero => simp [show f=1 from h]
  | succ n ih =>
    obtain ⟨a,b,g,rfl,hg⟩ := h
    rw [mul_act,Nat.cast_succ]
    exact (abs_sub_le _ (act g x) _).trans (by linarith [move a b (act g x),ih hg])

theorem interpolate {a b u v : ℝ} (h : a < b) (h' : b < a+1)
    (k : u < v) (k' : v < u+1) : ∃ f : U, act f a = u ∧ act f b = v := by
  obtain ⟨g,hg,e⟩ := bump (by norm_num : (1:ℝ) ≤ 0+1)
    (show b-a ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show v-u ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
  refine ⟨tr u * g * tr (-a),?_,?_⟩
  · simp [hg _ (outside_left (by norm_num))]
  · rw [mul_act,mul_act,tr_act,tr_act,show -a+b=b-a by ring,e];ring

theorem up {t : ℝ} (h : 0 < t) (h' : t < 2) :
    ∃ a b : U, act ⁅a,b⁆ 0=t := by
  let u := t/2
  let v := (u+1)/2
  let w := (v+1)/2
  obtain ⟨a,ha,ha'⟩ : ∃ a : U, act a v=u ∧ act a w=t := by
    apply interpolate <;> dsimp [w,v,u] <;> linarith
  obtain ⟨b,hb,hb'⟩ : ∃ b : U, act b u=0 ∧ act b v=w := by
    apply interpolate <;> dsimp [w,v,u] <;> linarith
  refine ⟨a,b,?_⟩
  change act a (act b (act a⁻¹ (act b⁻¹ 0))) = t
  rw [← hb,inv_act,← ha,inv_act,hb',ha']

theorem short_step {t : ℝ} (h : |t| < 2) : ∃ f : U, Cost 1 f ∧ act f 0=t := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · obtain ⟨a,b,e⟩ := up (neg_pos.mpr ht) (by linarith [(abs_lt.mp h).1])
    have he : Cost 1 ⁅a,b⁆⁻¹ := by
      rw [show ⁅a,b⁆⁻¹ = ⁅b,a⁆ by simp only [commutatorElement_def];group]
      exact single _ _
    refine ⟨_,he.conj (tr t),?_⟩
    rw [mul_act,mul_act,tr_inv,tr_act,tr_act,add_zero,← e,inv_act,add_zero]
  · subst t
    exact ⟨1,by simpa using single (1:U) 1,rfl⟩
  obtain ⟨a,b,e⟩ := up ht (by linarith [(abs_lt.mp h).2])
  exact ⟨_,single _ _,e⟩

theorem march {t : ℝ} (h : |t| < 2) (n : ℕ) :
    ∃ f : U, Cost n f ∧ act f 0=n*t := by
  obtain ⟨f,hf,e⟩ := short_step h
  induction n with
  | zero => exact ⟨1,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,eg⟩ := ih
    rw [Nat.add_comm n 1]
    refine ⟨_,(hf.conj (tr (n*t))).add hg,?_⟩
    rw [mul_act,eg,mul_act,mul_act,tr_inv,tr_act,tr_act,neg_add_cancel,e]
    push_cast;ring

theorem small_cost {f : U} {a b : ℝ} (h : On (band a b) f) (ha : a < b) (hb : b < a+1) :
    Cost 1 f := by
  obtain ⟨l,u,hl,hr,hd⟩ := margins hb
  obtain ⟨A,T,_,_,rfl⟩ := local_comm hl ha hr hd.le h
  exact single _ _

theorem cost_upper {f : U} {k : ℕ} (h : |act f 0| < 2*k) : Cost (k+4) f := by
  have hk : (0:ℝ) < k := by linarith [abs_nonneg (act f 0)]
  have he : |act f 0/k| < 2 := by rw [abs_div,abs_of_pos hk,div_lt_iff₀ hk];exact h
  obtain ⟨g,hg,e⟩ := march he k
  rw [mul_div_cancel₀ _ hk.ne'] at e
  have h0 : act (g⁻¹*f) 0 = 0 := by rw [mul_act,← e,inv_act]
  obtain ⟨p,q,r,s,hp,hq,hr,hs,eq⟩ := fragments h0
  have H := ((small_cost hp (by norm_num) (by norm_num)).add
    (small_cost hq (by norm_num) (by norm_num))).add
      ((small_cost hr (by norm_num) (by norm_num)).add (small_cost hs (by norm_num) (by norm_num)))
  rw [eq] at H
  simpa using hg.add H

end DiagonalAmalgam.Rot
end
