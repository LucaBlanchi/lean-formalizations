module

public import Proofs.Thin
public import Proofs.Product

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset

variable {G H : Type} [Group G] [Group H] {S : Finset G} {T : Finset H}

lemma mix_mem {z : G × H} :
    z ∈ mix S T ↔ (∃ s ∈ S, (s,1) = z) ∨ ∃ t ∈ T, (1,t) = z := by
  simp only [mix,mem_union,mem_image]
  rfl

lemma sum_mix (hs : 1 ∉ S) (T : Finset H) (f : G × H → ℝ) :
    (∑ z ∈ mix S T, f z) = (∑ s ∈ S, f (s,1)) + (∑ t ∈ T, f (1,t)) := by
  have l : Function.Injective (MonoidHom.inl G H) := fun _ _ e => congrArg Prod.fst e
  have r : Function.Injective (MonoidHom.inr G H) := fun _ _ e => congrArg Prod.snd e
  have d : Disjoint (S.image (MonoidHom.inl G H)) (T.image (MonoidHom.inr G H)) := by
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨s,a,rfl⟩ := mem_image.mp hz
    obtain ⟨t,_,e⟩ := mem_image.mp h
    exact hs ((show s = 1 from congrArg Prod.fst e.symm) ▸ a)
  rw [mix,sum_union d,sum_image l.injOn,sum_image r.injOn]
  rfl

lemma length_step (hs : GoodMark S) (x : G) {s} (h : s ∈ S) :
    length S (s*x) ≤ length S x + 1 := (Path.step h (reachable hs x)).upper
@[simp] lemma length_one : length S 1 = 0 := Nat.eq_zero_of_le_zero Path.nil.upper

lemma mix_dist (hs : GoodMark S) (ht : GoodMark T) (hu : GoodMark (mix S T)) (z : G × H) :
    length (mix S T) z = length S z.1 + length T z.2 := by
  apply le_antisymm
  · have l := (reachable hs z.1).map (MonoidHom.inl G H)
      (T := mix S T) (fun s h => mix_mem.mpr (.inl ⟨s,h,rfl⟩))
    have r := (reachable ht z.2).map (MonoidHom.inr G H)
      (T := mix S T) (fun t h => mix_mem.mpr (.inr ⟨t,h,rfl⟩))
    simpa [MonoidHom.inl,MonoidHom.inr] using (l.mul r).upper
  suffices ∀ n z, Path (mix S T) n z → length S z.1 + length T z.2 ≤ n from
    this _ z (reachable hu z)
  intro n x p
  induction p with
  | nil => simp
  | @step n x s h _ ih =>
    rcases mix_mem.mp h with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
    · simp only [Prod.fst_mul,Prod.snd_mul,one_mul]
      have := length_step hs x.1 ha
      omega
    simp only [Prod.fst_mul,Prod.snd_mul,one_mul]
    have := length_step ht x.2 ha
    omega

lemma proportion {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m:ℝ)/(m+n:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

lemma mix_speed {v w : ℝ} (hs : GoodMark S) (hu : GoodMark (mix S T))
    (ht : GoodMark T) (d : 0 < S.card) (e : 0 < T.card)
    (card : (mix S T).card = S.card+T.card) (a : HasSpeed S v) (b : HasSpeed T w) :
    HasSpeed (mix S T) ((S.card*v+T.card*w)/(S.card+T.card:ℝ)) := by
  let p := (S.card:ℝ)/(S.card+T.card:ℝ)
  let q := (T.card:ℝ)/(T.card+S.card:ℝ)
  have l (f : G → ℝ) (x : G × H) :
      (∑ s ∈ mix S T, f (s*x).1)/(mix S T).card =
        p*((∑ a ∈ S, f (a*x.1))/S.card) + (1-p)*f x.1 := by
    rw [sum_mix hs.1,card]
    simp only [Prod.fst_mul,one_mul,sum_const,nsmul_eq_mul,Nat.cast_add,p]
    field_simp; ring
  have r (f : H → ℝ) (x : G × H) :
      (∑ s ∈ mix S T, f (s*x).2)/(mix S T).card =
        q*((∑ a ∈ T, f (a*x.2))/T.card) + (1-q)*f x.2 := by
    rw [sum_mix hs.1,card]
    simp only [Prod.snd_mul,one_mul,sum_const,nsmul_eq_mul,Nat.cast_add,q]
    field_simp; ring
  have eq : (S.card*v+T.card*w)/(S.card+T.card:ℝ) = v*p+w*q := by
    unfold p q; rw [add_comm (T.card:ℝ)]; ring
  unfold HasSpeed
  simp only [mix_dist hs ht hu,Nat.cast_add,mean_add,add_div,eq]
  have L := projection S (mix S T) Prod.fst rfl p l
  have R := projection T (mix S T) Prod.snd rfl q r
  simp only [show ∀ n, _ from fun n => L n (fun x => (length S x:ℝ)),
    show ∀ n, _ from fun n => R n (fun x => (length T x:ℝ))]
  exact (thin_limit (proportion d e) a).add (thin_limit (proportion e d) b)

end Cheeger.Speed
