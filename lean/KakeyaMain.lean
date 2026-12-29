import KakeyaParameters

open Set Filter Topology

noncomputable section
namespace Kakeya

def tails : Pattern := fun n m => n ≤ m

theorem unbounded_iff {D : Set ℕ} : Hits tails D ↔ D.Infinite := by
  constructor
  · intro h hf
    obtain ⟨m,hm⟩ := hf.bddAbove
    obtain ⟨n,hn,hi⟩ := h (m+1)
    exact Nat.not_succ_le_self m (hn.trans (hm hi))
  · intro h m
    obtain ⟨n,hn,e⟩ := h.exists_gt m
    exact ⟨n,e.le,hn⟩

variable {G : Set Ln} {D : Set ℕ} {B : Set Pt}

theorem remove_mark (hd : Done tails G) (D : Set ℕ) (m : ℕ) :
    plane G D \ {mark m} = plane G (D \ {m}) := by
  ext p
  constructor
  · rintro ⟨h|⟨n,hn,rfl⟩,ne⟩
    · exact Or.inl h
    · exact Or.inr ⟨n,⟨hn, fun h => ne (congrArg mark (show n=m from h))⟩,rfl⟩
  · rintro (h|⟨n,⟨hn,ne⟩,rfl⟩)
    · refine ⟨Or.inl h, ?_⟩
      intro e
      exact base_mark hd m ((show p = mark m from e) ▸ h)
    · exact ⟨Or.inr ⟨n,hn,rfl⟩,fun h => ne (mark_inj h)⟩

theorem tail_subsets (hd : Done tails G) :
    (B ⊆ plane G univ ∧ HasLines B) ↔
    ∃ D : Set ℕ, D.Infinite ∧ B = plane G D := by
  rw [precise hd]
  simp only [subset_univ, true_and, unbounded_iff]

theorem deletable (hd : Done tails G) (sub : B ⊆ plane G univ) (rich : HasLines B) :
    ∃ m, mark m ∈ B ∧ HasLines (B \ {mark m}) := by
  obtain ⟨E,he,rfl⟩ := (tail_subsets hd).mp ⟨sub,rich⟩
  obtain ⟨m,hm⟩ := he.nonempty
  refine ⟨m,(mem_mark hd).mpr hm,?_⟩
  rw [remove_mark hd, line_test hd, unbounded_iff]
  exact he.sdiff (finite_singleton m)

theorem tail_order :
    ∃ K : Set (ℝ × ℝ), (∀ m, mark m ∉ K) ∧
      ∀ B : Set (ℝ × ℝ), (B ⊆ K ∪ range mark ∧ HasLines B) ↔
      ∃ D : Set ℕ, D.Infinite ∧ B = K ∪ mark '' D := by
  obtain ⟨G,hd⟩ := stages tails
  refine ⟨base G,base_mark hd,fun B => ?_⟩
  simpa only [plane,image_univ] using (tail_subsets (B := B) hd)

theorem counterexample :
    ∃ A : Set (ℝ × ℝ), HasLines A ∧
      (∀ B ⊆ A, HasLines B →
        IsGδ B ∧ IsGδ Bᶜ ∧ MeasurableSet B ∧
        IsGδ (lineSet B) ∧ IsGδ (lineSet B)ᶜ ∧
        (∀ a : ℝ, {b : ℝ | Whole B (a,b)}.Countable) ∧
        (∀ a ∉ specials, ∃! b : ℝ, Whole B (a,b)) ∧
        ∃ m : ℕ, mark m ∈ B ∧ HasLines (B \ {mark m})) := by
  obtain ⟨G,hd⟩ := stages tails
  refine ⟨plane G univ,(line_test hd).mpr (unbounded_iff.mpr infinite_univ),?_⟩
  intro B sub rich
  have remove := deletable hd sub rich
  obtain ⟨E,_,rfl⟩ := (tail_subsets hd).mp ⟨sub,rich⟩
  obtain ⟨r1,r2,r3⟩ := plane_regular hd E
  obtain ⟨r4,r5⟩ := parameters_regular hd E
  refine ⟨r1,r2,r3,r4,r5,all_at_slope_countable hd E,?_,remove⟩
  intro a ha
  obtain ⟨b,hb⟩ := (hasLines_iff _).mp rich a
  refine ⟨b,hb,fun c hc => ?_⟩
  exact congrArg Prod.snd (other_unique hd hc hb ha rfl)

-- Problem 4.2 of Liang Yu, with no restrictions on B or its subsets.
theorem Yu42 :
    ¬ (∀ A : Set (ℝ × ℝ), MeasurableSet A →
      (∀ a : ℝ, ∃ b : ℝ, ∀ x : ℝ, (x,a*x+b) ∈ A) →
      ∃ B ⊆ A, (∀ a : ℝ, ∃ b : ℝ, ∀ x : ℝ, (x,a*x+b) ∈ B) ∧
        ∀ C ⊆ B, (∀ a : ℝ, ∃ b : ℝ, ∀ x : ℝ, (x,a*x+b) ∈ C) → C = B) := by
  obtain ⟨A,hA,test⟩ := counterexample
  obtain ⟨_,_,meas,_⟩ := test A Subset.rfl hA
  intro claim
  obtain ⟨B,sub,hB,hmin⟩ := claim A meas hA
  obtain ⟨_,_,_,_,_,_,_,m,hm,hred⟩ := test B sub hB
  have eq := hmin (B \ {mark m}) Set.sdiff_subset hred
  have h : mark m ∈ B \ {mark m} := eq.symm ▸ hm
  exact h.2 rfl

end Kakeya

#print axioms Kakeya.unbounded_iff
#print axioms Kakeya.remove_mark
#print axioms Kakeya.tail_subsets
#print axioms Kakeya.deletable
#print axioms Kakeya.tail_order
#print axioms Kakeya.counterexample
#print axioms Kakeya.Yu42
