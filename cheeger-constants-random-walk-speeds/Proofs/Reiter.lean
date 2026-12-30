module

public import Proofs.Derived

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Finset

variable {α G H : Type} [Group G] [Group H]

lemma Trial.finite (t : Trial α) : ∃ S : Finset α, t.All (fun a => a ∈ S) := by
  induction t with
  | pure a => exact ⟨{a},mem_singleton_self _⟩
  | choose ι k ih =>
    choose S h using ih
    exact ⟨univ.biUnion S,fun i => (h i).imp fun a ha =>
      mem_biUnion.mpr ⟨i,mem_univ _,ha⟩⟩

/-- Finite approximate invariance, tested against functions between zero and one. -/
def Reiter (G : Type) [Group G] :=
  ∀ S : Finset G, ∀ ε : ℝ, 0 < ε → ∃ t : Trial G, ∀ s ∈ S, ∀ f : G → ℝ,
    (∀ x, f x ∈ Set.Icc (0:ℝ) 1) → t.avg (fun x => f (s*x)) ≤ t.avg f + ε

lemma Reiter.abelian (A : Type) [CommGroup A] : Reiter A := by
  intro S ε pos
  obtain ⟨n,h⟩ := exists_nat_gt (1/ε)
  let N := n+1
  have hn : (0:ℝ) < N := by unfold N; positivity
  have one : 1 ≤ ε*N := by
    rw [div_lt_iff₀ pos] at h
    unfold N; push_cast; linarith
  induction S using Finset.induction_on with
  | empty => exact ⟨.pure 1,by simp⟩
  | insert a S _ ih =>
    obtain ⟨t,ht⟩ := ih
    let r := Trial.uniform (Fin (n+1))
    refine ⟨r.bind fun i => t.map fun x => a^i.val*x,?_⟩
    intro s hs f hf
    simp only [Trial.avg_bind,Trial.avg_map]
    rcases mem_insert.mp hs with e|e
    · subst s
      rw [Trial.interchange r t,Trial.interchange r t]
      conv_rhs => rhs; rw [← t.avg_const ε]
      rw [← Trial.avg_add]
      refine Trial.mono _ fun x => ?_
      let p (i : ℕ) := f (a^i*x)
      have eq (i : Fin (n+1)) : f (a*(a^i.val*x)) = p (i.val+1) := by
        simp [p,pow_succ',mul_assoc]
      simp only [eq,r,Trial.avg_uniform,Fintype.card_fin]
      change (∑ i : Fin (n+1), p (i.val+1)) / (N:ℝ) ≤
        (∑ i : Fin (n+1), p i.val) / (N:ℝ) + ε
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
      simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ]
      have h0 : 0 ≤ p 0 := (hf _).1
      have h1 : p (n+1) ≤ 1 := (hf _).2
      linarith
    conv_rhs => rhs; rw [← r.avg_const ε]
    rw [← Trial.avg_add]
    refine Trial.mono _ fun i => ?_
    simpa only [mul_left_comm s] using ht s e (fun x => f (a^i.val*x)) (fun _ => hf _)

lemma Reiter.ext (q : G →* H) (sur : Function.Surjective q)
    (a : Reiter q.ker) (b : Reiter H) : Reiter G := by
  choose r hr using sur
  intro S ε pos
  obtain ⟨t,ht⟩ := b (S.image q) (ε/2) (by linarith)
  obtain ⟨E,he⟩ := t.finite
  let coc (s : G) (x : H) : q.ker := ⟨(r (q s * x))⁻¹*(s*r x),by
    simp [MonoidHom.mem_ker,hr]⟩
  obtain ⟨u,hu⟩ := a ((S ×ˢ E).image fun p => coc p.1 p.2) (ε/2) (by linarith)
  refine ⟨t.bind fun x => u.map fun k => r x * k.val,?_⟩
  intro s hs f hf
  let F (x : H) := u.avg fun k => f (r x*k.val)
  have bd (x : H) : F x ∈ Set.Icc (0:ℝ) 1 := by
    have e := u.all_of_forall (fun _ => True.intro)
    exact ⟨e.lower (fun _ _ => (hf _).1),e.upper (fun _ _ => (hf _).2)⟩
  have top := ht _ (mem_image_of_mem q hs) F bd
  have le (x : H) (hx : x ∈ E) :
      u.avg (fun k => f (s*(r x*k.val))) ≤ F (q s*x)+ε/2 := by
    have hm : coc s x ∈ (S ×ˢ E).image (fun p => coc p.1 p.2) :=
      mem_image.mpr ⟨(s,x),mem_product.mpr ⟨hs,hx⟩,rfl⟩
    have eq (k : q.ker) : r (q s*x) * (coc s x*k).val = s*(r x*k.val) := by
      change r (q s*x) * ((r (q s*x))⁻¹*(s*r x)*k.val) = _
      group
    simpa only [eq,F] using hu _ hm (fun k => f (r (q s*x)*k.val)) (fun _ => hf _)
  simp only [Trial.avg_bind,Trial.avg_map]
  refine (he.mono le).trans ?_
  rw [Trial.avg_add,Trial.avg_const]
  change _ ≤ t.avg F + ε
  linarith

lemma Depth.kernel {n : ℕ} (a : Depth G (n+1)) :
    Depth (Abelianization.of (G := G)).ker n := by
  let K := (Abelianization.of (G := G)).ker
  have eq (j : ℕ) : (derivedSeries K j).map K.subtype = derivedSeries G (j+1) := by
    induction j with
    | zero =>
      rw [derivedSeries_zero,Subgroup.map_top,Subgroup.range_subtype]
      exact Abelianization.ker_of G
    | succ j ih =>
      rw [derivedSeries_succ,Subgroup.map_commutator,ih]; rfl
  apply Subgroup.map_injective K.subtype_injective
  rw [eq,Subgroup.map_bot]
  exact a

theorem Depth.reiter {n : ℕ} (a : Depth G n) : Reiter G := by
  induction n generalizing G with
  | zero =>
    intro S ε he
    refine ⟨.pure 1,fun s _ f _ => ?_⟩
    have e : s = 1 := Subgroup.mem_bot.mp (a ▸ (Subgroup.mem_top s : s ∈ derivedSeries G 0))
    simp [e,he.le]
  | succ n ih =>
    exact Reiter.ext Abelianization.of (QuotientGroup.mk'_surjective _) (ih a.kernel)
      (Reiter.abelian _)

end Cheeger.Speed
