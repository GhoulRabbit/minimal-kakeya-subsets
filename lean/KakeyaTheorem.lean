import KakeyaRational
import KakeyaJoints

open Set Filter Topology

noncomputable section
namespace Kakeya

/- The same exceptional sets work for every countable incidence matrix.
   Uniform selection as the matrix varies is proved separately in the paper. -/
theorem common_enclosures :
    ∃ (U R : Set Pt) (V S : Set Ln),
      IsOpen U ∧ R.Countable ∧ IsClosed R ∧
      (∀ p ∈ R, RatVal p.1 ∧ RatVal p.2) ∧
      IsGδ V ∧ IsGδ Vᶜ ∧ S.Countable ∧ IsClosed S ∧
      (∀ l ∈ S, RatVal l.1 ∧ RatVal l.2) ∧
      ∀ P : ℕ → ℕ → Prop, ∃ K : Set (ℝ × ℝ),
        (∀ m, mark m ∉ K) ∧
        (∀ D : Set ℕ, let B := K ∪ mark '' D
          U ⊆ B ∧ B ⊆ U ∪ R ∧ V ⊆ lineSet B ∧ lineSet B ⊆ V ∪ S ∧
          IsGδ B ∧ IsGδ Bᶜ ∧ IsGδ (lineSet B) ∧ IsGδ (lineSet B)ᶜ) ∧
        (∀ B : Set Pt, (B ⊆ K ∪ range mark ∧ HasLines B) ↔
          ∃ D, (∀ n, ∃ m, P n m ∧ m ∈ D) ∧ B = K ∪ mark '' D) ∧
        (ContainsMinimal (K ∪ range mark) ↔ HasMinCover P) := by
  refine ⟨wallᶜ, cage, ordinary, enclosure,
    wall_closed.isOpen_compl,cage_countable,cage_closed,fun _ h => rational_points h,
    ordinary_regular.1,ordinary_regular.2,enclosure_countable,enclosure_closed,
    fun _ h => rational_parameters h,?_⟩
  intro P
  obtain ⟨G,hd⟩ := stages P
  refine ⟨base G,base_mark hd,?_,?_,?_⟩
  · intro D
    obtain ⟨p,q,_⟩ := plane_regular hd D
    have param := parameters_split hd D
    have left : ordinary ⊆ lineSet (plane G D) := by
      rw [param]
      exact subset_union_left
    have right : lineSet (plane G D) ⊆ ordinary ∪ enclosure := by
      rw [param]
      exact union_subset_union_right _ inter_subset_right
    refine ⟨fun _ h => Or.inl (Or.inl h),?_,left,right,p,q,parameters_regular hd D⟩
    intro x hx
    by_cases hw : x ∈ wall
    · exact Or.inr (plane_inside hd D ⟨hx,hw⟩)
    exact Or.inl hw
  · simpa only [plane,image_univ,subset_univ,true_and,Hits] using
      (fun B : Set Pt => precise (D := univ) (B := B) hd)
  · simpa only [plane,image_univ] using minimal_iff hd

end Kakeya

#print axioms Kakeya.common_enclosures
