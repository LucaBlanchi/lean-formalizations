module
public import Proofs.RFTrace
@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}


variable {H K : Type} [Group H] [Group K] (f : Root →* H) (L : H → K) (j : Letter)

def spin (i : Letter) (z : H × K) : H × K :=
  if i = key j then (z.1,z.2 * L z.1) else (z.1 * f (projected j i),z.2)

variable (hi : ∀ a, L a * L a = 1)

include hi in
theorem spin_sq (i : Letter) : Involutive (spin f L j i) := by
  rintro ⟨p,r⟩
  by_cases h : i = key j
  · simp [spin,h,mul_assoc,hi]
  · simp [spin,h,mul_assoc,← map_mul,proj_sq]

def wheel (i : Letter) : Equiv.Perm (H × K) := Involutive.toPerm _ (spin_sq f L j hi i)

theorem spin_eval (w : List Letter) (a : H) (p : Root) (r : K) :
    ((w.map (wheel f L j hi)).prod)⁻¹ (a * f p,r) =
    (a * f (p * disp (projected j) w),
      r * ((traceAt (projected j) (key j) p w).map (fun z => L (a * f z))).prod) := by
  induction w generalizing p r with
  | nil => simp [disp,traceAt]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,mul_inv_rev,Equiv.Perm.mul_apply]
    change ((l.map (wheel f L j hi)).prod)⁻¹ (spin f L j i (a * f p,r)) = _
    by_cases h : i = key j
    · have he : projected j i = 1 := by subst i; exact Subtype.ext ((columns true).idle j)
      simp only [spin,h,ite_true,ih]
      simp [traceAt,disp_cons,show projected j (key j) = 1 by rw [← h,he],mul_assoc]
    · rw [spin,ite_eq_right h,mul_assoc,← map_mul,ih,disp_cons,traceAt,ite_eq_right h,mul_assoc]

theorem wheel_relation {E : Set Root} (hc : ∀ a b, edge (f '' E) a b → Commute (L a) (L b))
    (w : List Letter) (hd : disp (projected j) w = 1)
    (ht : Erases (edge E) (traceAt (projected j) (key j) 1 w)) :
    (w.map (wheel f L j hi)).prod = 1 := by
  apply inv_eq_one.mp
  apply Equiv.ext
  rintro ⟨a,r⟩
  have h := spin_eval f L j hi w a 1 r
  have eq := erasure_transfer (R := edge E) ht (fun _ _ hp hn => (hn hp).elim)
    (fun z => L (a * f z)) (fun _ => hi _) (fun x y h => hc _ _ (by
      have hh := maps_edges f h
      simpa [edge] using hh))
  rw [eq,hd] at h
  simpa only [map_one,mul_one,Equiv.Perm.one_apply] using h

theorem finite_ctrl (n : ℕ) (x : Bits) : Group.ResiduallyFinite
    (Subgroup.closure (range (letterMark (columns true) ((levels n).selection x)))) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  obtain ⟨w,rfl⟩ := (ctrl_mark n x).word g
  rw [ne_eq,ctrl_id] at hg
  by_cases hd : ∀ j, disp (projected j) w = 1
  · obtain ⟨i,hi⟩ := not_forall.mp (fun h => hg ⟨hd,h⟩)
    obtain ⟨H,_,_,f,hf⟩ := finite_edges n x _ hi
    obtain ⟨K,_,_,L,hs,hc,hn⟩ := detect_word (fun _ _ h => Or.symm h) _ hf
    obtain ⟨F,hF⟩ := lift_mark (ctrl_mark n x) (T := wheel f L i hs)
      (fun a => Equiv.ext (spin_sq f L i hs a)) (by
        intro u hu
        obtain ⟨h1,h2⟩ := (ctrl_id _ _ _).mp hu
        exact wheel_relation f L i hs hc u (h1 i) (h2 i))
    refine ⟨_,inferInstance,inferInstance,F,?_⟩
    intro e
    rw [hF] at e
    have hh := spin_eval f L i hs w 1 1 1
    rw [e,hd] at hh
    simp at hh
    exact hn (by rw [List.map_map];exact hh.symm)
  · obtain ⟨i,hi⟩ := not_forall.mp hd
    obtain ⟨H,_,_,q,hq⟩ := finite_test _ hi
    obtain ⟨F,hF⟩ := lift_mark (ctrl_mark n x) (proj_sq i)
      (fun u hu => ((ctrl_id _ _ _).mp hu).1 i)
    refine ⟨_,inferInstance,inferInstance,q.comp F,?_⟩
    rw [MonoidHom.comp_apply,hF]
    exact hq

end
end SpectralRadii.Walk
