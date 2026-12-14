import KakeyaMain
import Mathlib.Order.Zorn

open Set Filter Topology

noncomputable section
namespace Kakeya

/- The finite multiplicity theorem and the equivalence for an arbitrary
   countable incidence matrix. -/
def ContainsMinimal (A : Set Pt) :=
  ∃ B ⊆ A, HasLines B ∧ ∀ C ⊆ B, HasLines C → C = B

def fibers (B : Set Pt) (a : ℝ) := {b : ℝ | Whole B (a,b)}

theorem chain_intersection (A : Set Pt) (small : ∀ a : ℝ, (fibers A a).Finite)
    (c : Set (Set Pt)) (hc : c ⊆ {B | B ⊆ A ∧ HasLines B})
    (chain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : HasLines (⋂₀ c) := by
  rw [hasLines_iff]
  intro a
  let f := fun B : Set Pt => fibers B a
  have mono : Monotone f := by
    intro B C sub b h
    exact Whole.up h sub
  have fin : (f '' c).Finite := by
    apply (small a).powerset.subset
    rintro D ⟨B,hB,rfl⟩
    exact mono (hc hB).1
  obtain ⟨_,⟨B,hB,rfl⟩,low⟩ := fin.exists_minimal_wrt id _ (hne.image f)
  obtain ⟨b,hb⟩ := (hasLines_iff B).mp (hc hB).2 a
  refine ⟨b,fun p hp => Set.mem_sInter.mpr ?_⟩
  intro C hC
  have sub : f B ⊆ f C := by
    rcases chain.total hB hC with he | he
    · exact mono he
    · exact (show f B = f C from low _ ⟨C,hC,rfl⟩ (mono he)).subset
  exact (show Whole C (a,b) from sub hb) p hp

theorem finite_multiplicity {A : Set Pt} (h : HasLines A)
    (small : ∀ a : ℝ, {b : ℝ | Whole A (a,b)}.Finite) : ContainsMinimal A := by
  let S := {B | B ⊆ A ∧ HasLines B}
  have lb : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ D ∈ S, ∀ C ∈ c, D ⊆ C := by
    intro c hc chain hne
    obtain ⟨B,hB⟩ := hne
    exact ⟨⋂₀ c,⟨(sInter_subset_of_mem hB).trans (hc hB).1,
      chain_intersection A small c hc chain ⟨B,hB⟩⟩,fun _ he => sInter_subset_of_mem he⟩
  obtain ⟨B,sub,hB⟩ := zorn_superset_nonempty S lb A ⟨Subset.rfl,h⟩
  exact ⟨B,sub,hB.prop.2,fun _ hs hl => hB.eq_of_le ⟨hs.trans sub,hl⟩ hs⟩

def HasMinCover (P : Pattern) : Prop :=
  ∃ D, Hits P D ∧ ∀ E ⊆ D, Hits P E → E = D

theorem minimal_iff {P : Pattern} {G : Set Ln} (hd : Done P G) :
    ContainsMinimal (plane G univ) ↔ HasMinCover P := by
  constructor
  · rintro ⟨B,hs,hb,hm⟩
    obtain ⟨D,_,hD,rfl⟩ := (precise hd).mp ⟨hs,hb⟩
    refine ⟨D,hD,?_⟩
    intro E he hE
    have eq := hm _ ((plane_order hd).mpr he) ((line_test hd).mpr hE)
    exact Subset.antisymm he ((plane_order hd).mp eq.symm.subset)
  · rintro ⟨D,hD,hm⟩
    refine ⟨plane G D, (plane_order hd).mpr (subset_univ _), (line_test hd).mpr hD,?_⟩
    intro B sub rich
    obtain ⟨E,he,hE,rfl⟩ := (precise hd).mp ⟨sub,rich⟩
    rw [hm _ he hE]

theorem countable_realization (P : Pattern) :
    ∃ K : Set Pt, (∀ m, mark m ∉ K) ∧
      (∀ D : Set ℕ, IsGδ (K ∪ mark '' D) ∧ IsGδ (K ∪ mark '' D)ᶜ ∧
        IsGδ (lineSet (K ∪ mark '' D)) ∧ IsGδ (lineSet (K ∪ mark '' D))ᶜ) ∧
      (∀ B : Set Pt, (B ⊆ K ∪ range mark ∧ HasLines B) ↔
        ∃ D, Hits P D ∧ B = K ∪ mark '' D) ∧
      (ContainsMinimal (K ∪ range mark) ↔ HasMinCover P) := by
  obtain ⟨G,hd⟩ := stages P
  refine ⟨base G,base_mark hd,?_,?_,?_⟩
  · intro D
    obtain ⟨p,q,_⟩ := plane_regular hd D
    exact ⟨p,q,parameters_regular hd D⟩
  · intro B
    simpa only [plane,image_univ,subset_univ,true_and] using
      (precise (D := univ) (B := B) hd)
  · simpa only [plane,image_univ] using minimal_iff hd

end Kakeya

#print axioms Kakeya.chain_intersection
#print axioms Kakeya.finite_multiplicity
#print axioms Kakeya.minimal_iff
#print axioms Kakeya.countable_realization
