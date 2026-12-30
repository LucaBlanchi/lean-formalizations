module
public import Proofs.Necessity.Endpoint
public import Proofs.Necessity.McMullen
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
@[expose] public noncomputable section
namespace EhrhartCaps.Nec
open Function Finset Filter
open scoped Classical

variable {d D j : ℕ} {p m : ℕ → ℕ} {P : Set (Fin d → ℝ)}

variable {h : ℕ}

theorem facets (hp : Polytope P D) (hh : 0 < h) (hd : h < D) (hit : Hits P h)
    (de : d = j+1) (endp : Ends (diff D j (diff h 2 (liftNat (L P)))))
    {F : Set (Fin d → ℝ)} (hf : Face P F) (df : dim F = j) : Meets F h := by
  obtain ⟨y,hy,gy⟩ := hit
  obtain ⟨V,hP,hV⟩ := hp
  let T := insert y V
  let m : ↥T := ⟨y,mem_insert_self y V⟩
  let W : ↥T → Fin d → ℝ := Subtype.val
  have he : Set.range W = (T:Set (Fin d → ℝ)) := by ext; simp [W]
  have hw : P = convexHull ℝ (Set.range W) := by
    rw [he]
    refine Set.Subset.antisymm (hP.le.trans (convexHull_mono (fun _ hz => mem_insert_of_mem hz)))
      (convexHull_min ?_ (by rw [hP];exact convex_convexHull _ _))
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hy
    exact hP.ge (subset_convexHull ℝ (V:Set (Fin d → ℝ)) hz)
  let a := fun i => i = m
  let ord := priority a
  have hm (i) : @LE.le _ ord.toLE m i := by
    by_cases e : i = m
    · subst i; exact @le_refl _ ord.toPreorder _
    exact @le_of_lt _ ord.toPreorder _ _ (prefers a m i rfl e)
  rw [hw] at hf endp
  refine facet_meets (V:=W) (m:=m) (d:=j) hm hh hd gy ?_ (by simpa) endp hf df
  exact fun i hi => hV i ((mem_insert.mp i.property).resolve_left (fun e => hi (Subtype.ext e)))

theorem last_period (hp : Polytope P D) (hd : 0 < D) (hne : (interior P).Nonempty)
    (pos : ∀ i < d, 0 < p i) (prof : Profile p P) (ind : Indices m P) (de : d = j+1) :
    p j = m j := by
  have hj : j < d := by omega
  have hne' := hne.mono interior_subset
  apply Nat.dvd_antisymm (mcmullen hp hd hne' pos prof ind hj)
  have he : Meets P (p j) := by
    refine ⟨0,?_,by simp [Grid.zero]⟩
    have he : affineSpan ℝ P = ⊤ := affineSpan_eq_top_of_nonempty_interior
      (hne.mono (interior_mono (subset_convexHull ℝ P)))
    rw [he];trivial
  have hpos := pos j hj
  obtain ⟨k,hit⟩ := (late hp hne' hd hpos he).exists
  let h := p j + k * D
  have hh : 0 < h := by unfold h;omega
  let R := (h+1) * (h*D)
  have hR : h < R := Nat.lt_of_succ_le (Nat.le_mul_of_pos_right (h+1) (by positivity))
  have hr := hh.trans hR
  have dr : D ∣ R := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have mr : h ∣ R := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have pR (i) (hi : i < d) := (period_dvd hp hd pos prof hi).trans dr
  obtain ⟨c,pc,tc,pp,eq⟩ := expansion prof hr pR
  have ph : Per h (c j) := (pp j hj h).mpr
    (dvd_add dvd_rfl (dvd_mul_of_dvd_right (period_dvd hp hd pos prof hj) k))
  have pl : Polytope P R := by
    obtain ⟨V,hV,hg⟩ := hp
    exact ⟨V,hV,fun i hi => enlarge (hg i hi) dr⟩
  rw [de] at pc tc
  rw [show d+1 = j+2 by omega] at eq
  have en := (roof pc mr hr hh ph (tc h)).replace (Nec.congr (Nec.congr eq.symm h 2) R j)
  have dv := (ind j (by simpa using hj.le) h hh).mp fun F hf df => facets pl hh hR hit de en hf df
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (index_dvd hp hd ind hj.le) k)).mp dv

end EhrhartCaps.Nec
