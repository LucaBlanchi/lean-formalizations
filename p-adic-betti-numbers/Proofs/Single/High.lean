module

public import Proofs.Single.Levels

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {p s : ℕ} [hp : Fact p.Prime]

def thick (p s d i : ℕ) (h : i ≤ d) : Subgroup (Layer p s) where
  carrier := {a | (p:Resid p s)^d ∣ a.x ∧ (p:Resid p s)^i ∣ a.z}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    exact ⟨dvd_add ha.1 hb.1, dvd_add (dvd_add ha.2 hb.2)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ h).trans ha.1) _)⟩
  inv_mem' := by
    intro a ha
    exact ⟨dvd_neg.mpr ha.1,dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ h).trans ha.1) _) ha.2⟩

theorem thick_index {i d : ℕ} (h : i ≤ d) (hd : d ≤ s) :
    (thick p s d i h).index = p^d * p^i := by
  let a := ZMod.castHom (Nat.pow_dvd_pow p hd) (Resid p d)
  let c := ZMod.castHom (Nat.pow_dvd_pow p (h.trans hd)) (Resid p i)
  let F (u : Layer p s) := (a u.x,c (u.z-u.x*u.y))
  have hs : Function.Surjective F := by
    rintro ⟨x,y⟩
    obtain ⟨b,hb⟩ := ZMod.castHom_surjective (Nat.pow_dvd_pow p hd) x
    obtain ⟨e,he⟩ := ZMod.castHom_surjective (Nat.pow_dvd_pow p (h.trans hd)) y
    exact ⟨⟨b,0,e⟩,by simp only [F,mul_zero,sub_zero]; exact Prod.ext hb he⟩
  have he (u v : Layer p s) : u⁻¹*v ∈ thick p s d i h ↔ F u = F v := by
    change _ ∣ (u⁻¹*v).x ∧ _ ∣ (u⁻¹*v).z ↔ _
    rw [Heis.x_mul,Heis.x_inv,Heis.z_mul,Heis.z_inv,Heis.x_inv,
      show u.x*u.y-u.z+v.z+ -u.x*v.y =
        (v.z-v.x*v.y)-(u.z-u.x*u.y)+(-u.x+v.x)*v.y by ring]
    simp only [F,Prod.mk.injEq]
    have hx : (p:Resid p s)^d ∣ -u.x+v.x ↔ a u.x = a v.x := by
      rw [reduce_zero hd,map_add,map_neg,neg_add_eq_zero]
    by_cases hz : (p:Resid p s)^d ∣ -u.x+v.x
    · have ht := dvd_mul_of_dvd_left ((pow_dvd_pow _ h).trans hz) v.y
      rw [and_iff_right hz,and_iff_right (hx.mp hz),dvd_add_left ht,reduce_zero (h.trans hd),
        map_sub,sub_eq_zero,eq_comm]
    simp [hz,hx.not.mp hz]
  rw [index_eq _ F hs he,Nat.card_prod,Nat.card_zmod,Nat.card_zmod]

def high (p s r : ℕ) : Slice (Layer p s) :=
  ⟨thick p s (r+1) (r+1) le_rfl,thick p s (r+1) r (by omega),
    fun _ h => ⟨h.1,(pow_dvd_pow _ (Nat.le_succ r)).trans h.2⟩⟩

theorem high_index {r : ℕ} (hr : r+1 ≤ s) :
    (high p s r).fine.index - (high p s r).coarse.index = (p-1)*p^(2*r+1) := by
  unfold high
  simp only [thick_index _ hr]
  rw [← pow_add,← pow_add,show r+1+(r+1)=2*r+1+1 by omega,show r+1+r=2*r+1 by omega,
    pow_succ',Nat.sub_mul,one_mul]

omit hp in
theorem high_meet {r : ℕ} (a : Slice (Layer p s)) (q : Layer p s)
    (h : ∀ z : Resid p s, (p : Resid p s)^r ∣ z →
      ∃ y, q⁻¹*(⟨0,y,z⟩ : Layer p s)*q ∈ a.fine) : clash (high p s r) a q := by
  intro u hu
  obtain ⟨y,hy⟩ := h u.z hu.2
  refine ⟨⟨0,y,u.z⟩,⟨by simpa using hu.1,?_⟩,hy,?_⟩
  · simp
    exact dvd_mul_of_dvd_left hu.1 _
  intro x hx
  refine ⟨by simpa using hx.1,?_⟩
  rw [show ((⟨0,y,u.z⟩ : Layer p s)*x*(⟨0,y,u.z⟩ : Layer p s)⁻¹).z =
      x.z-x.x*y by simp; ring]
  exact dvd_sub hx.2 (dvd_mul_of_dvd_left hx.1 _)

theorem high_clash {r : ℕ} (hr : r+1 ≤ s) {a b : Fin (p^(r+1))} (h : a ≠ b) :
    clash (high p s r) (high p s r) ((Heis.X (a.val : Resid p s))⁻¹ * Heis.X (b.val : Resid p s)) := by
  rw [Heis.inv_xx]
  apply high_meet
  intro z hz
  obtain ⟨y,hy⟩ := solve_step hr (difference hr b.isLt a.isLt
    (fun e => h (Fin.ext e.symm))) hz
  refine ⟨y,⟨?_,?_⟩⟩ <;> simp [Heis.X,hy]
  rw [← add_mul,sub_add_sub_cancel,sub_self,zero_mul]; exact dvd_zero _

end PadicBetti.Single
