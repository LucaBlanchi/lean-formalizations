module
public import Proofs.Power.Pro

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

lemma bounded {A : Type} [Group A] (f : G →* A) (comm : ∀ a b, Commute (f a) (f b))
    (pos : 0 < p) (exp : ∀ a, f a ^ p = 1) (S : Finset G) :
    ∃ T : Set G, T.Finite ∧ ∀ x ∈ Subgroup.closure (S : Set G), ∃ t ∈ T, f x = f t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨{1},Set.finite_singleton _,fun x hx => ⟨1,rfl,by rw [show x=1 by simpa using hx]⟩⟩
  | @insert a S _ ih =>
    obtain ⟨T,ht,hT⟩ := ih
    let L := Subgroup.closure (S : Set G)
    refine ⟨Set.image2 (fun n t => a^n*t) (Set.Iio p) T,
      (Set.finite_Iio p).image2 _ ht, ?_⟩
    intro x hx
    suffices h : ∃ n : ℕ, ∃ z ∈ L, f x = f a ^ n * f z by
      obtain ⟨n,z,hz,e⟩ := h
      obtain ⟨t,ht,et⟩ := hT z hz
      refine ⟨_,⟨n%p,Nat.mod_lt n pos,t,ht,rfl⟩,?_⟩
      rw [e,et,map_mul,map_pow]
      conv => lhs; lhs; rhs; rw [← Nat.mod_add_div n p]
      rw [pow_add,pow_mul,exp,one_pow,mul_one]
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases Finset.mem_insert.mp hy with rfl|hs
      · exact ⟨1,1,L.one_mem,by simp⟩
      · exact ⟨0,y,Subgroup.subset_closure hs,by simp⟩
    | one => exact ⟨0,1,L.one_mem,by simp⟩
    | mul x y _ _ u v =>
      obtain ⟨m,z,hz,e⟩ := u
      obtain ⟨n,w,hw,d⟩ := v
      exact ⟨m+n,z*w,L.mul_mem hz hw,by
        rw [map_mul,e,d,map_mul,pow_add,← mul_assoc, mul_assoc (f a ^ m),
          ((comm z a).pow_right n).eq,mul_assoc, mul_assoc, mul_assoc]⟩
    | inv x _ u =>
      obtain ⟨m,z,hz,e⟩ := u
      have ha : (f a)⁻¹ = f a ^ (p-1) := by
        rw [inv_eq_iff_mul_eq_one,← pow_succ',Nat.sub_add_cancel pos,exp]
      exact ⟨(p-1)*m,z⁻¹,L.inv_mem hz,by
        rw [map_inv,e,((comm a z).pow_left m).eq,mul_inv_rev,← inv_pow,ha,pow_mul,map_inv]⟩

variable [TopologicalSpace G]
abbrev modP (p i : ℕ) := QuotientGroup.mk' (P p i : Subgroup G)

lemma eq_mod : modP p i a = modP p i b ↔ a⁻¹*b ∈ P p i := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  exact QuotientGroup.eq_one_iff _

lemma eq_finite : modP p i a = modP p i b ↔ ∀ N : TestOpen p G,
    proj p i (π N a) = proj p i (π N b) := by
  simp only [eq_mod,test,map_mul,map_inv]
  exact forall_congr' fun N => by rw [← ker,map_mul,map_inv,inv_mul_eq_one]

lemma lift_mod (h : modP p 1 a = modP p 1 b) (i : ℕ) :
    modP p (i+1) (a^(p^i)) = modP p (i+1) (b^(p^i)) := by
  induction i with
  | zero => simpa
  | succ k ih =>
    apply eq_finite.mpr
    intro N
    rw [pow_succ,pow_mul,pow_mul,map_pow,map_pow]
    exact same_power (eq_finite.mp ih N)

variable [IsTopologicalGroup G]

lemma closedFiber (p i : ℕ) (a : G) : IsClosed {x | modP p i a = modP p i x} := by
  simp only [eq_mod]
  exact (closedP p i).preimage (show Continuous (fun x : G => a⁻¹*x) by fun_prop)

variable [Fact p.Prime]

lemma cover (fg : DenseFG G) :
    ∃ T : Set G, T.Finite ∧ ∀ x, ∃ t ∈ T, modP p 1 x = modP p 1 t := by
  obtain ⟨S,hS⟩ := fg
  have comm (a b : G) : Commute (modP p 1 a) (modP p 1 b) := by
    change modP p 1 a * modP p 1 b = _
    rw [← map_mul, ← map_mul,eq_mod,test]
    intro N
    rw [map_mul,map_inv,map_mul,map_mul]
    exact shift (i:=0) (by simp [D]) _
  have exp (a : G) : modP p 1 a ^ p = 1 := by
    rw [← map_pow, ← map_one (modP p 1),eq_mod,test]
    intro N
    rw [mul_one,map_inv,map_pow]
    exact Subgroup.inv_mem _ (step (i:=0) (by simp [D]))
  obtain ⟨T,f,h⟩ := bounded (modP p 1) comm (Fact.out : p.Prime).pos exp S
  refine ⟨T,f,fun x => ?_⟩
  have hc := f.isClosed_biUnion (fun t _ => closedFiber p 1 t)
  have he : x ∈ ⋃ t ∈ T, {a | modP p 1 t = modP p 1 a} :=
    closure_minimal (fun y hy => by
      obtain ⟨t,ht,et⟩ := h y hy
      exact Set.mem_iUnion₂.mpr ⟨t,ht,et.symm⟩) hc (hS x)
  obtain ⟨t,ht,e⟩ := Set.mem_iUnion₂.mp he
  exact ⟨t,ht,Eq.symm e⟩

end NonNormalTower.Power
