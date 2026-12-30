module

public import Proofs.Stabilize.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Transport along bounded jumps and along arbitrary blocks of squares. -/
@[expose] public noncomputable section
namespace AMC.Stabilize
open Filter Topology

variable {d x y s i u : Seq} {D : ℕ → ℝ} {v : ℝ} {S T : ℕ → Prop}

lemma Model.shift (h : Model d D v x i S) {k : ℕ}
    (e : ∀ᶠ n in F, s n = i n + k) (p : ∀ᶠ n in F, S n → T n) :
    Model d D v x s T := by
  obtain ⟨a,u,f⟩ := h
  have eq : (fun n => raw x i n / 2^k) =ᶠ[F] raw x s := by
    filter_upwards [e] with n hn
    unfold raw
    rw [hn,pow_add,div_div]
  refine ⟨_,u,f.ratio.shift k,f.positive,f.residual,?_,?_,?_,
    fun q hq => (f.control q hq).shift k e,?_⟩
  · rw [div_mul_eq_mul_div]
    exact (f.limit.div_const _).congr' eq
  · filter_upwards [eq,f.lower] with n z l
    rw [←z,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right l (by positivity)
  · filter_upwards [eq,f.exactAt,p] with n z l r
    rw [←z,div_mul_eq_mul_div]
    exact fun h => r (l ((div_left_inj' (by positivity)).mp h))
  intro q hq
  have z := (f.error q hq).div_const ((2:ℝ)^k)
  rw [zero_div] at z
  refine z.congr' ?_
  filter_upwards [eq,e] with n hn en
  unfold err zoom
  rw [←hn,en,pow_add];field_simp

lemma Model.extend (h : Model d D v x i S)
    (e : ∀ᶠ n in F, i n ≤ s n) (p : ∀ᶠ n in F, S n → T n)
    (eq : ∀ᶠ n in F, y n = x n ^ (2^(s n-i n))) :
    Model d D v y s T := by
  obtain ⟨a,u,f⟩ := h
  let w := fun n => u n ^ (2^(s n-i n))
  have run (a b : Seq) (r : ∀ᶠ n in F, b n = a n ^ (2^(s n-i n))) :
      raw a i =ᶠ[F] raw b s := by
    filter_upwards [r,e] with n en hn
    unfold raw
    rw [en,lg_pow,Nat.cast_pow,Nat.cast_ofNat]
    conv_rhs => rhs;rw [←Nat.add_sub_of_le hn,pow_add]
    field_simp
  have z := run x y eq
  have same (q : Seq) : zoom u i q =ᶠ[F] zoom w s q := by
    filter_upwards [run u w (Eventually.of_forall fun _ => rfl)] with n en
    exact congrArg (· * 2^q n) en
  refine ⟨_,w,f.ratio,?_,?_,f.limit.congr' z,?_,?_,?_,?_⟩
  · filter_upwards [eq,f.positive] with n en hn
    rw [en];positivity
  · exact f.residual.mono fun _ pn => pow_pos pn _
  · exact (z.and f.lower).mono fun _ ⟨en,hn⟩ => hn.trans_eq en
  · exact (z.and (p.and f.exactAt)).mono fun _ ⟨en,pn,hn⟩ r => pn (hn (r.trans en.symm))
  · intro q hq C hc
    exact (f.control q hq C (((same q).and hc).mono fun _ ⟨en,hn⟩ => en.trans_le hn)).congr (same q)
  intro q hq
  refine (f.error q hq).congr' ?_
  filter_upwards [z,same q] with n zn sn
  unfold err;rw [zn,sn]

lemma start (d x : Seq) (p : ∀ᶠ n in F, 0 < x n)
    (l : Lim (raw x d) v) (e : ∀ᶠ n in F, S n) :
    Model d (raw x d) v x d S := by
  refine ⟨1,fun _ => 1,⟨1,1,by decide,by norm_num⟩,p,Eventually.of_forall fun _ => by decide,
    by simpa using l,Eventually.of_forall fun n => by simp,e.mono fun _ en _ => en,?_,?_⟩
  · intro q _ _ _
    exact Classified.zero.congr (Eventually.of_forall fun _ => by simp [zoom])
  intro q _
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ => by simp [err,zoom])

end AMC.Stabilize
