module
public import Proofs.Cover

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Function
variable {F B K : Type*} [Group F] [Group B] [Group K]
variable (p : F →* B) (hp : Surjective p)

def X : F →* (cover p hp).Vertex :=
  (cover p hp).pair.comp ((proj p).prod 1)

def Y : F →* (cover p hp).Vertex :=
  (cover p hp).pair.comp ((1 : F →* Cover p).prod (proj p))

theorem xy_comm (a b : F) : Commute (X p hp a) (Y p hp b) := by
  change (cover p hp).pair (proj p a,1) * (cover p hp).pair (1,proj p b) =
    (cover p hp).pair (1,proj p b) * (cover p hp).pair (proj p a,1)
  rw [← map_mul,← map_mul]; simp

theorem xy_edge (a : F) : X p hp a * Y p hp a = (cover p hp).edge (p a) := by
  change (cover p hp).pair (proj p a,1) * (cover p hp).pair (1,proj p a) =
    (cover p hp).edge ((cover p hp).π (proj p a))
  rw [← map_mul,Central.edge_lift]
  simp

theorem xy_generate (z : (cover p hp).Vertex) : ∃ a b, z = X p hp a * Y p hp b := by
  obtain ⟨⟨u,v⟩,rfl⟩ := QuotientGroup.mk'_surjective (cover p hp).diagonal z
  obtain ⟨a,rfl⟩ := proj_onto p u
  obtain ⟨b,rfl⟩ := proj_onto p v
  refine ⟨a,b,?_⟩
  change (cover p hp).pair (proj p a,proj p b) =
    (cover p hp).pair (proj p a,1) * (cover p hp).pair (1,proj p b)
  rw [← map_mul]
  simp

theorem lift_pair (x y : F →* K) (h : ∀ a b, Commute (x a) (y b))
    (kill : ∀ a ∈ p.ker, x a * y a = 1) :
    ∃ t : (cover p hp).Vertex →* K, t.comp (X p hp) = x ∧ t.comp (Y p hp) = y := by
  obtain ⟨u,hu⟩ := descend_factor p x (by
    intro a ha b
    rw [eq_inv_of_mul_eq_one_left (kill a ha),Commute.inv_right_iff]
    exact h b a)
  obtain ⟨v,hv⟩ := descend_factor p y (by
    intro a ha b
    rw [eq_inv_of_mul_eq_one_right (kill a ha),Commute.inv_right_iff]
    exact (h a b).symm)
  let f : Cover p × Cover p →* K :=
    combine (u.comp (MonoidHom.fst _ _)) (v.comp (MonoidHom.snd _ _)) (by
      intro a b
      change Commute (u a.1) (v b.2)
      obtain ⟨c,hc⟩ := proj_onto p a.1
      obtain ⟨d,hd⟩ := proj_onto p b.2
      rw [← hc,← hd,hu,hv]; exact h _ _)
  have he : (cover p hp).diagonal ≤ f.ker := by
    rintro ⟨a,b⟩ ⟨e,ha⟩
    change a = b at e
    subst b
    obtain ⟨c,rfl⟩ := proj_onto p a
    change u (proj p c) * v (proj p c) = 1
    rw [hu,hv]
    exact kill c ha
  refine ⟨QuotientGroup.lift _ f he,MonoidHom.ext ?_,MonoidHom.ext ?_⟩
  · intro a
    change u (proj p a) * v 1 = x a
    rw [hu,map_one,mul_one]
  · intro a
    change u 1 * v (proj p a) = y a
    rw [hv,map_one,one_mul]

end DiagonalAmalgam
