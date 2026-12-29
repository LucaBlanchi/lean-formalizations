module
public import Proofs.Radius

@[expose] public section
open Classical Function Set Filter
namespace SpectralRadii.Walk
noncomputable section
variable {G I : Type} [Group G] [Fintype I] {S : I → G}

def reflect (i : Fin 2) : Root := move (Fin.castLE (by decide : 2 ≤ 5) i)

theorem line_mark : Mark (small reflect) :=
  small_mark _ (fun _ _ h => Fin.ext (congrArg (fun z : Color => z.val) (root_mark.inj h)))
    (fun _ => root_mark.nontriv _) (fun _ => root_mark.square _)

theorem line_inf : Infinite (Subgroup.closure (range reflect)) := by
  let a := small reflect 0 * small reflect 1
  have act (n : ℕ) : (a^n).val.val = ((Code.marker n).map generator).prod := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Code.marker,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← ih,← mul_assoc]
      rfl
  apply Infinite.of_injective (fun n : ℕ => a^n)
  intro n m h
  change a^n = a^m at h
  have e := act n
  rw [h,act] at e
  have he (k : ℕ) : (Code.marker k).IsChain (· ≠ ·) := by
    simpa [Code.word,Code.tailWord] using Code.chain k []
  have hx := read_stack _ (he m)
  rw [e,read_stack _ (he n)] at hx
  have hl := congrArg List.length hx
  simp at hl
  omega

theorem line_top {S : Fin 2 → G} (h : Mark S) : Top S 2 := by
  apply top_of_super h ⟨fun _ => 1,by simp,by simp [adj]⟩
  rintro l ⟨f,pf,hf⟩
  let A := {a | ∃ g i, a = f (g * S i) / f g}
  have ha : A.Nonempty := ⟨_,1,0,rfl⟩
  have hn : (0:ℝ) ∈ lowerBounds A := by
    rintro _ ⟨g,i,rfl⟩
    exact (div_pos (pf _) (pf _)).le
  let r := sInf A
  have lb (g : G) (i : Fin 2) : r * f g ≤ f (g * S i) :=
    (le_div_iff₀ (pf _)).mp (csInf_le ⟨0,hn⟩ (show f (g*S i) / f g ∈ A from ⟨g,i,rfl⟩))
  have hi (g : G) (i : Fin 2) : f (g * S i) ≤ (l-r)*f g := by
    have hh := hf g
    simp [adj,Fin.sum_univ_two] at hh
    fin_cases i <;> norm_num <;> linarith [lb g 0,lb g 1]
  have hi' (g : G) (i : Fin 2) : f g ≤ (l-r)*f (g * S i) := by
    simpa [mul_assoc,h.square] using hi (g*S i) i
  have hd : 0 < l-r := pos_of_mul_pos_left ((pf _).trans_le (hi 1 0)) (pf _).le
  have he : 1/(l-r) ≤ r := by
    apply le_csInf ha
    rintro _ ⟨g,i,rfl⟩
    rw [div_le_div_iff₀ hd (pf _),one_mul,mul_comm _ (l-r)]
    exact hi' g i
  have hr : 0 ≤ r := le_csInf ha hn
  by_contra! hlt
  nlinarith [(div_le_iff₀ hd).mp he,sq_nonneg (r-1),div_pos zero_lt_one hd]

def singleMark (_ : Unit) : Equiv.Perm Bool := Equiv.swap false true

theorem single : (1:ℝ) ∈ Y 1 := by
  have h : Mark (small singleMark) := small_mark _ (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ he => by have := DFunLike.congr_fun he false; simp [singleMark] at this)
    (fun _ => by simp [singleMark])
  exact ⟨_,_,_,_,_,by simp,h,by simpa using full_finite h,inferInstance⟩

theorem pad {i : ℕ} {x : ℝ} (h : x ∈ Y i) (k : ℕ) : x + k ∈ Y (i+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc x,← Nat.add_assoc]
    exact add_Y _ _ _ _ ih single

theorem ones (d : ℕ) (hd : 2 ≤ d) : atDegree d 1 := by
  have aux (k : ℕ) : ∃ (G I : Type) (_ : Group G) (_ : Fintype I) (S : I → G),
      Infinite G ∧ Group.ResiduallyFinite G ∧ Fintype.card I = 2+k ∧ Mark S ∧ Top S ((2+k : ℕ) : ℝ) := by
    induction k with
    | zero => exact ⟨_,_,_,_,_,line_inf,inferInstance,by simp,line_mark,by simpa using line_top line_mark⟩
    | succ k ih =>
      obtain ⟨G,I,_,_,S,hG,hr,hI,hs,hh⟩ := ih
      obtain ⟨H,J,_,_,T,hJ,ht,ht',hrH⟩ := single
      refine ⟨G × H,I ⊕ J,inferInstance,inferInstance,cart S T,?_,inferInstance,by simp [hI,hJ];omega,cart_mark hs ht,?_⟩
      · exact Infinite.of_injective (fun g : G => (g,(1:H))) (fun _ _ h => congrArg Prod.fst h)
      convert add_top hs ht hh ht' using 1
      push_cast;ring
  obtain ⟨G,I,_,_,S,hG,hr,hI,hs,hh⟩ := aux (d-2)
  rw [Nat.add_sub_of_le hd] at hh hI
  have hp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  simpa [hI,hp.ne'] using realize hs hh

end
end SpectralRadii.Walk
