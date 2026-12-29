module
public import Proofs.Trial
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}

/-- Translating the labels acts by endomorphisms (and hence by
automorphisms when the labels generate). -/
def TransitiveMark {G I : Type} [Group G] [AddCommGroup I] (S : I → G) :=
  ∀ a : I, ∃ f : G →* G, ∀ i, f (S i) = S (i+a)

theorem shift_letter (D : Set Base) (a i j : Letter) :
    letterMark (columns true) D (i+a) j = letterMark (columns true) D i (j+a) := by
  have he (k : Color) : slots j k = i+a ↔ slots (j+a) k = i := by
    change place k - j = i+a ↔ place k - (j+a) = i
    rw [← sub_sub,← sub_eq_iff_eq_add]
  have hs : motion (slots j) (i+a) = motion (slots (j+a)) i := by
    by_cases h : i+a ∈ range (slots j)
    · obtain ⟨k,hk⟩ := h
      rw [← (he k).mp hk, moving, show slots (j+a) k = i from (he k).mp hk,← hk,moving]
    · have h' : i ∉ range (slots (j+a)) := fun ⟨k,hk⟩ => h ⟨k,(he k).mpr hk⟩
      simp only [motion,ite_eq_right h,ite_eq_right h']
  have hu : i+a = 32-j ↔ i = 32-(j+a) := by
    rw [← sub_sub,← eq_sub_iff_add_eq]
  apply Equiv.ext
  intro x
  change forward (columns true) D j (i+a) x = forward (columns true) D (j+a) i x
  simp only [forward,columns,ite_true,hs,hu]

theorem ctrl_transitive (n : ℕ) (x : Bits) : TransitiveMark (ctrl n x) := by
  intro a
  obtain ⟨f,hf⟩ := lift_mark (ctrl_mark n x) (T := fun i => ctrl n x (i+a))
    (fun _ => (ctrl_mark n x).square _) (by
      intro w hw
      rw [ctrl,small_id] at hw
      have h : (w.map (fun i => ctrl n x (i+a))).prod = ((w.map (· + a)).map (ctrl n x)).prod := by
        rw [List.map_map];rfl
      rw [h,ctrl,small_id]
      funext j
      let F := Pi.evalMonoidHom (fun _ : Letter => Equiv.Perm (World Base)) j
      let L := Pi.evalMonoidHom (fun _ : Letter => Equiv.Perm (World Base)) (j+a)
      suffices F (((w.map (· + a)).map (letterMark (columns true) ((levels n).selection x))).prod) =
          L ((w.map (letterMark (columns true) ((levels n).selection x))).prod) by
        rw [hw,map_one] at this; exact this
      simp only [map_list_prod,List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => shift_letter _ a i j))
  exact ⟨f,fun i => by simpa using hf [i]⟩

theorem copies_transitive {G I : Type} [Group G] [AddCommGroup I] {S : I → G}
    (ht : TransitiveMark S) (m : ℕ) [NeZero m] : TransitiveMark (copies m S) := by
  rintro ⟨a,b⟩
  obtain ⟨f,hf⟩ := ht b
  let L : Free m G →* Free m G := lift (M := fun _ : Fin m => G)
    (fun i => (embed (i+a)).comp f)
  refine ⟨L,?_⟩
  rintro ⟨i,j⟩
  change L (embed i (S j)) = embed (i+a) (S (j+b))
  rw [← hf]
  exact lift_of _ _

/-- Attain an interval on symmetric markings admitting colour translations. -/
theorem transitive_interval :
    ∃ (R : ℕ) (a b : ℝ), 0 < R ∧ 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ c ∈ Icc a b, ∃ (G I : Type) (_ : Group G) (_ : AddCommGroup I)
        (_ : Fintype I) (S : I → G), Group.ResiduallyFinite G ∧
          Fintype.card I = R ∧ Mark S ∧ TransitiveMark S ∧ Top S (R*c) := by
  let m := 1000000000
  let R := m*65
  have : NeZero m := ⟨by decide⟩
  have hd : 10000000000 ≤ (m : ℝ)*65 := by norm_num [m]
  obtain ⟨N,hN⟩ := exists_nat_gt (100*log ((m:ℝ)*65))
  let L := levels N
  obtain ⟨v,hv,hr,he⟩ := explicit_interval true L (d := (m:ℝ)*65) (c := m)
    (by linarith) (by simp [L,levels];linarith) (by positivity) (opt_cont m (by linarith))
  have H (x : Bits) :
      Top (copies m (ctrl N x)) (v x) ∧ v x ≤ 4 * √((m:ℝ)*65) := by
    have eq (t : ℝ) : res (ctrl N x) t 1 = t * green (counts ((columns true).words L.selection)) x t := by
      unfold res green ctrl
      simp only [L,close_count]
    exact top_formula (ctrl_mark N x) (by simp [Letter]) hd (v := v x) (by simp_rw [eq]; exact hv x)
  obtain ⟨u,hu,hu'⟩ := exists_between he
  have rp : 0 < (R:ℝ) := by positivity
  have eR : (R:ℝ) = (m:ℝ)*65 := by simp [R]
  refine ⟨R,u/R,v (fun _ => true)/R,by decide,div_pos
    (lt_of_le_of_lt (H _).1.1.1 hu) rp,(div_lt_div_iff_of_pos_right rp).mpr hu',?_,?_⟩
  · rw [div_lt_one rp,eR]
    nlinarith [(H (fun _ => true)).2,Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)*65),
      sq_nonneg (√((m:ℝ)*65)-8)]
  intro c hc
  have mem : R*c ∈ range v := by
    rw [hr,mul_comm]
    exact ⟨hu.le.trans ((div_le_iff₀ rp).mp hc.1),(le_div_iff₀ rp).mp hc.2⟩
  obtain ⟨x,hx⟩ := mem
  have : Group.ResiduallyFinite (Subgroup.closure (range (letterMark (columns true)
      ((levels N).selection x)))) := finite_ctrl N x
  exact ⟨_,_,_,_,_,copies m (ctrl N x),free_rf,by simp [R,Letter],
    copies_mark (ctrl_mark _ _) _,copies_transitive (ctrl_transitive _ _) _,hx ▸ (H x).1⟩

end
end SpectralRadii.Walk
