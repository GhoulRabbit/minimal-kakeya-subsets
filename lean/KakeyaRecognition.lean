import KakeyaStages
import Mathlib.Analysis.Real.Cardinality

open Set Filter Topology

noncomputable section
namespace Kakeya

def base (G : Set Ln) : Set Pt :=
  {p | p ∉ wall ∨ p = (0,0) ∨ ∃ l ∈ G, On l p}

def plane (G : Set Ln) (D : Set ℕ) := base G ∪ mark '' D

variable {P : Pattern} {G : Set Ln} {D : Set ℕ}

theorem base_mark (hd : Done P G) (m : ℕ) : mark m ∉ base G := by
  rintro (h|h|⟨l,hl,h⟩)
  · exact h (wall_xaxis (value m))
  · exact (value_pos m).ne' (congrArg Prod.fst h)
  exact (hd.ok l hl).2.2.2.2 m h

theorem mem_mark (hd : Done P G) {m : ℕ} : mark m ∈ plane G D ↔ m ∈ D := by
  constructor
  · rintro (h|⟨i,hi,e⟩)
    · exact (base_mark hd m h).elim
    exact mark_inj e ▸ hi
  exact fun h => Or.inr ⟨m,h,rfl⟩

theorem plane_inside (hd : Done P G) (D : Set ℕ) : plane G D ∩ wall ⊆ cage := by
  rintro p ⟨(h|h|⟨l,hl,h⟩)|⟨m,_,rfl⟩,hw⟩
  · exact (h hw).elim
  · exact Or.inl h
  · obtain ⟨f,_,hb,hu,_⟩ := hd.ok l hl
    exact of_support f hb hu hw h
  exact mark_caged m

theorem plane_regular (hd : Done P G) (D : Set ℕ) :
    IsGδ (plane G D) ∧ IsGδ (plane G D)ᶜ ∧ MeasurableSet (plane G D) :=
  points_regular (fun _ h => Or.inl (Or.inl h)) (plane_inside hd D)

theorem good_ray {a : ℝ} (ha : a ∉ slopes) : Whole (base G) (ray a) := by
  intro p h
  change p.2 = a*p.1+0 at h
  rw [add_zero] at h
  by_cases hx : p.1 = 0
  · exact Or.inr (Or.inl (Prod.ext hx (by simpa [hx] using h)))
  left
  rintro (he|⟨s,hs,eq⟩)
  · exact hx he
  exact ha ((mul_right_cancel₀ hx (eq.symm.trans h)) ▸ hs)

theorem full_ray (hd : Done P G) {a : ℝ} (h : Whole (plane G D) (ray a)) :
    a ∉ slopes := by
  intro ha
  apply Set.not_countable_univ (α := ℝ)
  apply (cage_countable.image Prod.fst).mono
  intro x _
  exact ⟨(x,a*x),plane_inside hd D ⟨h (x,a*x) (add_zero _).symm, Or.inr ⟨a,ha,rfl⟩⟩,rfl⟩

theorem wish_axis {n m : ℕ} {p : Pt} (ho : On (wish n m) p) (hy : p.2 = 0) :
    p = mark m := by
  change p.2 = dir n*p.1 + -(dir n*value m) at ho
  exact Prod.ext (mul_left_cancel₀ (dir_pos n).ne'
    (show dir n*p.1 = dir n*value m by linarith only [ho,hy])) hy

theorem complete_wish (hd : Done P G) {n m : ℕ}
    (he : P n m) (hm : m ∈ D) : Whole (plane G D) (wish n m) := by
  intro p hon
  by_cases hz : p.2 = 0
  · exact (wish_axis hon hz).symm ▸ ((mem_mark hd).mpr hm)
  by_cases hw : p ∈ wall
  · exact Or.inl (Or.inr (Or.inr (hd.cover p
      ⟨hw,hz,wish n m,⟨n,m,he,rfl⟩,hon⟩)))
  exact Or.inl (Or.inl hw)

theorem classify (hd : Done P G) {l : Ln} :
    Whole (plane G D) l ↔ (l.2 = 0 ∧ l.1 ∉ slopes) ∨ l ∈ G ∨
      ∃ n m, P n m ∧ l = wish n m ∧ m ∈ D := by
  constructor
  · intro full
    by_cases hb : l.2 = 0
    · left
      have hh : l = ray l.1 := Prod.ext rfl hb
      exact ⟨hb,full_ray hd (show Whole (plane G D) (ray l.1) from hh ▸ full)⟩
    right
    by_cases hi : Intended P l
    · obtain ⟨n,m,he,rfl⟩ := hi
      exact Or.inr ⟨n,m,he,rfl,(mem_mark hd).mp (full _ (mark_on n m))⟩
    rcases hd.guard l (full_suspect (plane_inside hd D) full hb) hb hi with
      hl | ⟨p,hp,hs,avoid⟩
    · exact Or.inl hl
    rcases full p hp with (h|h|⟨k,hk,h⟩)|⟨m,_,hm⟩
    · exact (h hs.1).elim
    · exact (hs.2.1 (congrArg Prod.snd h)).elim
    · exact (avoid k hk h).elim
    · exact (hs.2.1 (congrArg Prod.snd hm.symm)).elim
  · rintro (⟨hb,ha⟩|hg|⟨n,m,he,rfl,hm⟩)
    · intro p h
      have hr : On (ray l.1) p := by
        change p.2 = l.1*p.1+0
        rw [←hb]
        exact h
      exact Or.inl (good_ray ha p hr)
    · exact fun _ h => Or.inl (Or.inr (Or.inr ⟨l,hg,h⟩))
    · exact complete_wish hd he hm

end Kakeya

#print axioms Kakeya.base_mark
#print axioms Kakeya.mem_mark
#print axioms Kakeya.plane_inside
#print axioms Kakeya.plane_regular
#print axioms Kakeya.good_ray
#print axioms Kakeya.full_ray
#print axioms Kakeya.wish_axis
#print axioms Kakeya.complete_wish
#print axioms Kakeya.classify
