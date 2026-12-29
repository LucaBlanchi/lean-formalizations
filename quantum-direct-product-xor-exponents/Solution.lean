module

public import Proofs

/-! Exact search and XOR exponents. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X Y A : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem hard_distribution (G : Games X) (h : Closed G) :
    ∃ p,law p ∧ rate (prior G p) = rate (worst G) ∧
      ∀ p',law p' → rate (worst G) ≤ rate (prior G p') := by
  obtain ⟨p,hp,he⟩ := hard h
  exact ⟨p,hp,le_antisymm he (comparison h hp),fun _ => comparison h⟩

theorem search_limit (enc : X → Cube A) {R : X → Y → Prop}
    (valid : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (root (worst (tasks enc R r))) atTop (𝓝 (rate (worst (tasks enc R r)))) ∧
    ∀ p,law p → Tendsto (root (prior (tasks enc R r) p)) atTop
      (𝓝 (rate (prior (tasks enc R r) p))) := by
  have h := closed_search enc valid hr
  exact ⟨(worst_regular h).limit,fun _ hp => (prior_regular h hp).limit⟩

theorem marginal_min (enc : X → Cube A) {R : X → Y → Prop}
    (valid : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p,law p ∧ rate (prior (tasks enc R r) p) = rate (worst (tasks enc R r)) ∧
      ∀ p',law p' → rate (worst (tasks enc R r)) ≤ rate (prior (tasks enc R r) p') := by
  exact hard_distribution _ (closed_search enc valid hr)

variable [Fintype A]

theorem search_formula (enc : X → Cube A) {R : X → Y → Prop}
    (ok : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) {p : Vec X} (hp : law p) :
    Tendsto (root (prior (tasks enc R r) p)) atTop
      (𝓝 (sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-2*r) * value enc R p z})) := by
  rw [(optimization ok hp hr).csInf_eq ⟨_,1/2,by norm_num,by norm_num,rfl⟩]
  exact (search_limit enc ok hr).2 p hp

theorem search_minimum (enc : X → Cube A) {R : X → Y → Prop}
    (ok : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) :
    IsLeast {d | ∃ p,law p ∧ d = sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-2*r) * value enc R p z}}
      (rate (worst (tasks enc R r))) := by
  obtain ⟨p,hp,he,h⟩ := marginal_min enc ok hr
  have eq (q : Vec X) (hq : law q) :
      sInf {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = z^(-2*r) * value enc R q z} =
      rate (prior (tasks enc R r) q) :=
    (optimization ok hq hr).csInf_eq ⟨_,1/2,by norm_num,by norm_num,rfl⟩
  refine ⟨⟨p,hp,by rw [eq p hp,he]⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  rw [eq q hq]
  exact h q hq

theorem inverse_formula {enc : X → Cube A} {R : X → Y → Prop} (he : Function.Injective enc)
    (ok : ∀ x,∃ y,R x y) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∀ p,law p → Tendsto (meanCost enc R p a) atTop (𝓝 (alberti enc R p a))) ∧
    Tendsto (sureCost enc R a) atTop (𝓝 (maxCost enc R a)) := by
  exact ⟨fun _ hp => prior_cost he ok hp ha ha',worst_cost he ok ha ha'⟩

theorem xor_distributional (enc : X → Cube A) {F : Vec X} (hF : ∀ x,F x*F x=1)
    {r : ℝ} (hr : 0 ≤ r) {p : Vec X} (hp : law p) :
    Tendsto (root (priorBias enc (signed p F) r)) atTop (𝓝 (biasRate enc (signed p F) r)) := by
  exact bias_limit enc hp hF hr

theorem xor_transitive {enc : X → Cube A} {F : Vec X} (hF : ∀ x,F x*F x=1)
    (hs : symmetric enc F) {r : ℝ} (hr : 0 ≤ r) :
    worstBias enc F r = priorBias enc (signed (uniformLaw X) F) r ∧
    Tendsto (root (worstBias enc F r)) atTop
      (𝓝 (biasRate enc (signed (uniformLaw X) F) r)) := by
  exact ⟨transitive_bias hs r,by rw [transitive_bias hs];exact bias_limit enc (uniform_law X) hF hr⟩

omit [Fintype X] [Nonempty X] in
theorem signed_measurement {enc : X → Cube A} {n t : ℕ} {f : Word X n → ℝ} :
    Interfere enc n t f ↔ Decision enc n t f := by
  exact measurement

omit [Nonempty X] [Fintype Y] [Fintype A] in
theorem restrict_support (enc : X → Cube A) (R : X → Y → Prop)
    {p : Vec X} (hp : law p) (F : Vec X) {z : ℝ} (hz : z^2 ≤ 1) :
    value enc R p z =
      value (fun x : {x // 0 < p x} => enc x) (fun x a => R x a) (fun x => p x) z ∧
    cohValue enc (signed p F) z = cohValue (fun x : {x // 0 < p x} => enc x)
      (fun x => signed p F x) z := by
  exact ⟨search_support enc R hp hz,xor_support enc hp F hz⟩

open Layers

theorem complementary_price {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    Function.Injective (code (n:=n) (h:=h)) ∧
    Real.sqrt (cohValue code (signed (uniformLaw (Label n h)) target) z) = responseAt b z h := by
  exact ⟨unique_label (by omega),by rw [layer_price hn hb hz hz',Real.sqrt_sq (response_bounds hb hz hz').1.le]⟩

theorem complementary_adversary {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b) :
    signedAdv (code (n:=n) (h:=h)) target = ((n:ℝ)+1)/(b+1) := by
  rw [layer_adv hn hb,exponent,←hn]
  push_cast
  rfl

theorem complementary_xor {n h b : ℕ} (hn : b+2*h=n) (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (root (worstBias (code (n:=n) (h:=h)) target r)) atTop (𝓝 (layerRate n h r)) ∧
    (r < 1 → layerRate n h r = 0) ∧ (r = 1 → layerRate n h r = (b:ℝ)/n) ∧
    (layerRate n h r = 1 ↔ signedAdv (code (n:=n) (h:=h)) target ≤ r) := by
  refine ⟨layer_limit (by omega) hr,rate_zero hn hb,?_,?_⟩
  · intro e;rw [e,rate_first hn hb,ratio,←hn];push_cast;rfl
  rw [layer_adv hn hb,rate_one hn hb]

omit [Fintype A] in
theorem subcritical_xor {enc : X → Cube A} {F : Vec X} (hf : ∀ i,F i*F i=1)
    {r : ℝ} (hr : 0 ≤ r) (hlt : r < signedAdv enc F) :
    ∃ c : ℝ,0 < c ∧ c < 1 ∧ ∀ᶠ n in atTop, ∀ a ∈ worstBias enc F r n, a ≤ c^n := by
  exact below_exp hf hr hlt

end DirectProduct
