module

public import Proofs.CountPoly

@[expose] public noncomputable section

namespace TwoProfiles.Tests
open Finset

variable {Q : Type} [Group Q] [Finite Q] {m b r : ℕ}

lemma Shape.rebase {G : Type} [Group G] (s : Shape G m b r)
    {D : Type} [Group D] (e : D ≃* s.D) :
    ∃ x : Pack D m b, Nonempty (x.GroupOf ≃* G) := by
  let x : Pack D m b :=
    ⟨s.ι, fun i => (s.U i).restrict e.toMonoidHom,s.killed,s.small⟩
  let f : x.GroupOf ≃* (Act.pi s.U).Split :=
    SemidirectProduct.congr (MulEquiv.refl (Act.pi s.U).M) e
      (fun _ => MulEquiv.ext fun _ => rfl)
  exact ⟨x,⟨f.trans s.e⟩⟩

/-- Uniform test order across different bases, by comparing every ordered
pair of bounded base groups in disjoint sets of variables. -/
theorem finite_shapes (h : (G T : Type) → [Group G] → [Group T] → ℕ)
    (det : Determines h)
    (cong : ∀ {G H : Type} [Group G] [Group H], (G ≃* H) →
      ∀ T : FG, h G T = h H T)
    (poly : ∀ D T : FG, Poly Pack.values (fun x : Pack D m b => (h x.GroupOf T : ℤ)))
    (r : ℕ) :
    ∃ n : ℕ, ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      Nonempty (Shape G m b r) → Nonempty (Shape H m b r) →
      (∀ T : FG, Nat.card T ≤ n → h G T = h H T) → Nonempty (G ≃* H) := by
  obtain ⟨I,_,D,hD⟩ := FG.finite_list r
  let F (i : I) (T : FG) (x : Pack (D i) m b) := (h x.GroupOf T : ℤ)
  have hc (i j : I) : ∃ n : ℕ, ∀ x y, (∀ T : FG, Nat.card T ≤ n → F i T x = F j T y) →
      ∀ T : FG, F i T x = F j T y := by
    let _ := Fintype.ofFinite (D i).G
    let _ := Fintype.ofFinite (D j).G
    exact Poly.compare (F i) (F j) (poly (D i)) (poly (D j))
  choose n hn using hc
  refine ⟨univ.sup (fun ij : I × I => n ij.1 ij.2),?_⟩
  intro G H _ _ _ _ hg hh hp
  obtain ⟨s⟩ := hg
  obtain ⟨t⟩ := hh
  obtain ⟨i,⟨ei⟩⟩ := hD s.D s.size
  obtain ⟨j,⟨ej⟩⟩ := hD t.D t.size
  obtain ⟨x,⟨ex⟩⟩ := s.rebase ei.symm
  obtain ⟨y,⟨ey⟩⟩ := t.rebase ej.symm
  have he (T : FG) (ht : Nat.card T ≤ n i j) : F i T x = F j T y := by
    have e := hp T (ht.trans (le_sup (f := fun ij : I × I => n ij.1 ij.2) (mem_univ (i,j))))
    exact congrArg Nat.cast ((cong ex T).trans (e.trans (cong ey T).symm))
  apply det
  intro T _ _
  let U : FG := ⟨T⟩
  exact (cong ex U).symm.trans ((Int.ofNat_inj.mp (hn i j x y he U)).trans (cong ey U))

theorem positive (hm : m ≠ 0) (h : Act.Bounded Q m) :
    Family Q m hL ∧ Family Q m hR := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨l,hl⟩ := finite_shapes (m := m) (b := b) hL determines_left
    (fun e T => hL_congr e (MulEquiv.refl T.G)) (fun D T => Pack.leftPoly hm T)
    (Nat.card Q * Act.limit Q b)
  obtain ⟨r,hr⟩ := finite_shapes (m := m) (b := b) hR determines_right
    (fun e T => hR_congr e (MulEquiv.refl T.G)) (fun D T => Pack.rightPoly hm T)
    (Nat.card Q * Act.limit Q b)
  constructor
  · refine ⟨l,?_⟩
    intro G H _ _ _ _ g h e
    exact hl G H (reduce_extension g hb) (reduce_extension h hb) fun T ht => e T ht
  · refine ⟨r,?_⟩
    intro G H _ _ _ _ g h e
    exact hr G H (reduce_extension g hb) (reduce_extension h hb) fun T ht => e T ht

theorem Family.left {Q : Type} [Group Q] (h : Family Q m hL) : Mixed Q m := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  intro G H _ _ _ _ g e t
  exact h G H g e (fun T _ _ hT => (t T hT).1)

theorem Family.right {Q : Type} [Group Q] (h : Family Q m hR) : Mixed Q m := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  intro G H _ _ _ _ g e t
  exact h G H g e (fun T _ _ hT => (t T hT).2)

end TwoProfiles.Tests
