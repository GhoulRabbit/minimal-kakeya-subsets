import KakeyaCovers

open Set Filter Topology

noncomputable section
namespace Kakeya

/- Parameter space of complete nonvertical lines. -/
def lineSet (A : Set Pt) := {l : Ln | Whole A l}
def ordinary : Set Ln := {l | l.2 = 0 ∧ l.1 ∉ slopes}
def enclosure : Set Ln := {l | l.1 ∈ slopes ∧ ∃ u ∈ coords, u*l.2 = 1}

theorem ordinary_regular : IsGδ ordinary ∧ IsGδ ordinaryᶜ := by
  have a : IsClosed {l : Ln | l.2 = 0} := isClosed_eq continuous_snd continuous_const
  have b : IsClosed {l : Ln | l.1 ∈ slopes} := slopes_compact.isClosed.preimage continuous_fst
  have eq : ordinary = {l : Ln | l.2 = 0} ∩ {l : Ln | l.1 ∈ slopes}ᶜ := rfl
  rw [eq,compl_inter,compl_compl]
  exact ⟨a.isGδ.inter b.isOpen_compl.isGδ, a.isOpen_compl.isGδ.union b.isGδ⟩

theorem enclosure_closed : IsClosed enclosure := by
  let : CompactSpace (↥coords) := isCompact_iff_compactSpace.mp coords_compact
  let E : Set (Ln × ↥coords) := {z | z.2.val * z.1.2 = 1}
  have hE : IsClosed E := isClosed_eq (by fun_prop) continuous_const
  have eq : enclosure = (Prod.fst ⁻¹' slopes) ∩ (Prod.fst '' E) := by
    ext l
    constructor
    · rintro ⟨h,u,hu,e⟩
      exact ⟨h,(l,⟨u,hu⟩),e,rfl⟩
    · rintro ⟨h,⟨p,u⟩,he,rfl⟩
      exact ⟨h,u.val,u.property,he⟩
  rw [eq]
  exact (slopes_compact.isClosed.preimage continuous_fst).inter
    (isClosedMap_fst_of_compactSpace E hE)

theorem enclosure_countable : enclosure.Countable := by
  apply ((slopes_countable.prod coords_countable).image
    (fun z : ℝ × ℝ => (z.1,1/z.2))).mono
  rintro l ⟨hf,u,hu,e⟩
  have ne : u ≠ 0 := by intro he; rw [he, zero_mul] at e; exact zero_ne_one e
  exact ⟨(l.1,u),⟨hf,hu⟩,Prod.ext rfl ((div_eq_iff ne).mpr (by rw [mul_comm, e]))⟩

theorem encl {l : Ln} (hf : l.1 ∈ slopes) (hb : l.2 ≠ 0) (hu : 1 / l.2 ∈ coords) :
    l ∈ enclosure := ⟨hf,1/l.2,hu,one_div_mul_cancel hb⟩

variable {P : Pattern} {G : Set Ln}

theorem parameters_split (hd : Done P G) (D : Set ℕ) :
    lineSet (plane G D) = ordinary ∪ (lineSet (plane G D) ∩ enclosure) := by
  ext l
  constructor
  · intro h
    rcases (classify hd).mp h with ho|hg|⟨n,m,_,rfl,_⟩
    · exact Or.inl ho
    · obtain ⟨hs,_,hne,hc,_⟩ := hd.ok l hg
      exact Or.inr ⟨h,encl hs hne hc⟩
    exact Or.inr ⟨h,encl (dir_slope n) (neg_ne_zero.mpr
      (mul_pos (dir_pos n) (value_pos m)).ne') (vert_mem m n)⟩
  · rintro (h|⟨h,_⟩)
    · exact (classify hd).mpr (Or.inl h)
    exact h

theorem parameters_regular (hd : Done P G) (D : Set ℕ) :
    IsGδ (lineSet (plane G D)) ∧ IsGδ (lineSet (plane G D))ᶜ := by
  let F := lineSet (plane G D) ∩ enclosure
  have hf : F ⊆ enclosure := inter_subset_right
  have eq : F = enclosure ∩ (enclosure \ F)ᶜ := by
    ext x
    simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
    exact ⟨fun h => ⟨hf h,fun z => z.2 h⟩,fun h => Classical.byContradiction
      (fun e => h.2 ⟨h.1,e⟩)⟩
  have reg : IsGδ F := by
    rw [eq]
    exact enclosure_closed.isGδ.inter (count_compl (enclosure_countable.mono Set.sdiff_subset))
  rw [parameters_split hd D,compl_union]
  exact ⟨ordinary_regular.1.union reg,
    ordinary_regular.2.inter (count_compl (enclosure_countable.mono hf))⟩

theorem all_at_slope_countable (hd : Done P G) (D : Set ℕ) (a : ℝ) :
    {b : ℝ | Whole (plane G D) (a,b)}.Countable := by
  apply ((enclosure_countable.image Prod.snd).insert 0).mono
  intro b hb
  have h : (a,b) ∈ lineSet (plane G D) := hb
  rw [parameters_split hd D] at h
  rcases h with h0 | h1
  · exact Or.inl h0.1
  · exact Or.inr ⟨(a,b),h1.2,rfl⟩

end Kakeya

#print axioms Kakeya.ordinary_regular
#print axioms Kakeya.enclosure_closed
#print axioms Kakeya.enclosure_countable
#print axioms Kakeya.encl
#print axioms Kakeya.parameters_split
#print axioms Kakeya.parameters_regular
#print axioms Kakeya.all_at_slope_countable
