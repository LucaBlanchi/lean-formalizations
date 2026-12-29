module

public import Proofs.Reduce

@[expose] public section
namespace CyclicBar

variable {m : ℕ} {z : Weighted (ZMod m)}

def pair4 (f : ZMod m → ZMod m → R) : Word (ZMod m) → R
  | i::j::_ => f i j
  | _ => 0

theorem pair_delta (a b c : ZMod m) (f : ZMod m → ZMod m → R) :
    delta4 (pair4 f) [a,b,c] = signed f a b c := by
  simp [delta4,pair4,alt,signed]; ring

theorem correction (u : Uniform4 z 3) (t : (twos z).length ≤ 1) :
    ∃ a b c : ZMod m, ∀ f : ZMod m → ZMod m → R,
      eval4 (twos z) (delta4 (pair4 f)) = 2 * signed f a b c := by
  rcases Nat.eq_zero_or_pos (twos z).length with h|h
  · exact ⟨0,0,0,fun f => by rw [List.length_eq_zero_iff.mp h]; simp [signed]⟩
  have e : (twos z).length = 1 := by omega
  obtain ⟨⟨p,w⟩,hp⟩ := List.length_eq_one_iff.mp e
  have r : (p,w) ∈ twos z := by rw [hp]; simp
  obtain ⟨r,s⟩ := List.mem_filter.mp r
  change (p == 2) = true at s
  obtain rfl := beq_iff_eq.mp s
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp (u _ r)
  exact ⟨a,b,c,fun f => by rw [hp]; simp [pair_delta]⟩

theorem decode (u : Uniform4 z 3) (v : R × Word (ZMod m)) (hv : v ∈ units z) :
    ∃ p a b c, v = (p,[a,b,c]) ∧ odd p := by
  obtain ⟨h,h'⟩ := List.mem_filter.mp hv
  obtain ⟨a,b,c,e⟩ := List.length_eq_three.mp (u _ h)
  refine ⟨v.1,a,b,c,by rw [← e],?_⟩
  simpa [odd] using h'

theorem cost_three [NeZero m] (hm : 8 ∣ m) (u : Uniform4 z 3)
    (h : Cycle4 z) (d : eval (reduction z) (oddTest 1) = 1) :
    8 ≤ cost z := by
  have hz := red_cycle h
  have b := three (by omega) _ (red_uniform u) hz d
  simp only [reduction,List.length_map] at b
  by_contra ht
  unfold cost at ht
  obtain ⟨x,y,t,he⟩ := List.length_eq_three.mp (show (units z).length = 3 by omega)
  obtain ⟨p,a,b,c,rfl,hp⟩ := decode u x (by rw [he]; simp)
  obtain ⟨q,i,j,k,rfl,hq⟩ := decode u y (by rw [he]; simp)
  obtain ⟨l,r,s,t,rfl,hl⟩ := decode u t (by rw [he]; simp)
  simp only [reduction,he,List.map_cons,List.map_nil] at d hz
  obtain ⟨x,y,w,hw⟩ := correction u (by omega)
  apply no_lift hm (mkValid (by omega) hz d)
  refine ⟨p,q,l,x,y,w,hp,hq,hl,fun f => ?_⟩
  have g := h (pair4 f)
  rw [split_terms,he,hw] at g
  simpa [pair_delta,add_assoc] using g

end CyclicBar
