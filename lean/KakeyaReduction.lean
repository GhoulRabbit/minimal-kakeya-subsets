import KakeyaClique

open Set Filter Topology

noncomputable section
namespace Kakeya

def Smallest (D : Set ℕ) : Prop :=
  Hits incidence D ∧ ∀ C ⊆ D, Hits incidence C → C = D

theorem delete_aux {D : Set ℕ} (hd : Valid D)
    {r : ℕ} (hr : ∀ i ∈ chosen D, i < r) : Valid (D \ {aux r}) := by
  have hv (i : ℕ) : vertex i ∈ D \ {aux r} ↔ vertex i ∈ D :=
    ⟨fun h => h.1,fun h => ⟨h,vx_ne _ _⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro i j lt
    rcases hd.1 i j lt with hi|hj|he
    · exact Or.inl ((hv i).mpr hi)
    · exact Or.inr (Or.inl ((hv j).mpr hj))
    exact Or.inr (Or.inr ⟨he,(tk_ne i j r).2⟩)
  · intro i j le
    by_cases h : vertex j ∈ D
    · exact Or.inr ((hv _).mpr h)
    have hl := le.trans_lt (hr j h)
    exact Or.inl ⟨(hd.2.1 i j le).resolve_right h,
      (show aux i ≠ aux r by unfold aux; omega)⟩
  · intro n
    obtain ⟨k,hk,hd'⟩ := hd.2.2 (max n (r+1))
    exact ⟨k,by omega,hd',(show aux k ≠ aux r by unfold aux; omega)⟩

theorem omissions {D : Set ℕ} (h : Smallest D) : (chosen D).Infinite := by
  intro hf
  have hc := (rules_iff _).mp h.1
  obtain ⟨m,hb⟩ := hf.bddAbove
  obtain ⟨r,hr,he⟩ := hc.2.2 (m+1)
  have h' := delete_aux (r := r) hc (fun i hi => lt_of_le_of_lt (hb hi) hr)
  have eq := h.2 _ Set.sdiff_subset ((rules_iff _).mpr h')
  have hmem : aux r ∈ D \ {aux r} := eq.symm ▸ he
  exact hmem.2 rfl

theorem choice_valid (J : Set ℕ) : Hits incidence (exactChoice J) := by
  have a (i : ℕ) : aux i ∈ exactChoice J := Or.inl ⟨i,rfl⟩
  refine (rules_iff _).mpr ⟨?_,fun i _ _ => Or.inl (a i),fun n => ⟨n,le_rfl,a n⟩⟩
  intro i j lt
  rw [recover_vertex,recover_vertex]
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,j,hj,lt,rfl⟩)))
    exact Or.inr (Or.inl hj)
  exact Or.inl hi

theorem forced_choice {D : Set ℕ} (hd : Hits incidence D) (many : (chosen D).Infinite) :
    exactChoice (chosen D) ⊆ D := by
  have hc := (rules_iff _).mp hd
  rintro _ (⟨i,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,j,hj,lt,rfl⟩)
  · obtain ⟨j,hj,lt⟩ := many.exists_gt i
    exact (hc.2.1 i j lt.le).resolve_right hj
  · exact Classical.byContradiction hi
  exact ((hc.1 i j lt).resolve_left hi).resolve_left hj

theorem choice_minimal {J : Set ℕ} (hi : J.Infinite) : Smallest (exactChoice J) := by
  refine ⟨choice_valid _,?_⟩
  intro S hs hS
  have sub : J ⊆ chosen S :=
    fun i h hv => (recover_vertex J i).mp (hs hv) h
  have many := hi.mono sub
  have low := forced_choice hS many
  have eq : chosen S = J := by
    refine Subset.antisymm ?_ sub
    intro i hi'
    obtain ⟨j,hj,lt⟩ := many.exists_gt i
    have t : token i j ∈ exactChoice (chosen S) :=
      Or.inr (Or.inr ⟨i,hi',j,hj,lt,rfl⟩)
    exact (recover_token (hs (low t))).1
  rw [eq] at low
  exact Subset.antisymm hs low

theorem all_minimal {D : Set ℕ} : Smallest D ↔ ∃ J : Set ℕ, J.Infinite ∧ D = exactChoice J := by
  constructor
  · intro h
    have hi := omissions h
    exact ⟨chosen D,hi,(h.2 _ (forced_choice h.1 hi) (choice_valid _)).symm⟩
  · rintro ⟨J,hi,rfl⟩
    exact choice_minimal hi

def MinInside (A B : Set Pt) : Prop :=
  B ⊆ A ∧ HasLines B ∧ ∀ C ⊆ B, HasLines C → C = B

theorem classify_minimal {G : Set Ln} (hd : Done incidence G)
    (E : Pattern) (B : Set Pt) :
    MinInside (plane G (available E)) B ↔
      ∃ J : Set ℕ, J.Infinite ∧ Clique E J ∧ B = plane G (exactChoice J) := by
  constructor
  · rintro ⟨sub,hB,m⟩
    obtain ⟨D,hs,hD,rfl⟩ := (precise hd).mp ⟨sub,hB⟩
    have hc : Smallest D := by
      refine ⟨hD,?_⟩
      intro C h hC
      have eq := m _ ((plane_order hd).mpr h) ((line_test hd).mpr hC)
      exact Subset.antisymm h ((plane_order hd).mp eq.symm.subset)
    obtain ⟨J,hi,rfl⟩ := all_minimal.mp hc
    exact ⟨J,hi,fits.mp hs,rfl⟩
  · rintro ⟨J,hi,hc,rfl⟩
    refine ⟨(plane_order hd).mpr (fits.mpr hc),(line_test hd).mpr (choice_valid J),?_⟩
    intro C sub rich
    obtain ⟨D,hD,hd',rfl⟩ := (precise hd).mp ⟨sub,rich⟩
    rw [(choice_minimal hi).2 _ hD hd']

theorem fixed_plane :
    ∃ K : Set (ℝ × ℝ), (∀ m, mark m ∉ K) ∧
      ∀ E : ℕ → ℕ → Prop, let A := K ∪ mark '' available E
        HasLines A ∧
        (∀ B ⊆ A, HasLines B → IsGδ B ∧ IsGδ Bᶜ ∧
          IsGδ (lineSet B) ∧ IsGδ (lineSet B)ᶜ) ∧
        (∀ B, MinInside A B ↔ ∃ J : Set ℕ, J.Infinite ∧ Clique E J ∧
          B = K ∪ mark '' exactChoice J) ∧
        (ContainsMinimal A ↔
          ∃ J : Set ℕ, J.Infinite ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → E i j) := by
  obtain ⟨G,hd⟩ := stages incidence
  refine ⟨base G,base_mark hd,?_⟩
  intro E
  refine ⟨(line_test hd).mpr (ambient_valid E),?_,classify_minimal hd E,?_⟩
  · intro B hs hb
    obtain ⟨D,_,_,rfl⟩ := (precise hd).mp ⟨hs,hb⟩
    obtain ⟨p,q,_⟩ := plane_regular hd D
    exact ⟨p,q,parameters_regular hd D⟩
  · constructor
    · rintro ⟨B,hb,hr,hm⟩
      obtain ⟨J,hi,hj,_⟩ := (classify_minimal hd E B).mp ⟨hb,hr,hm⟩
      exact ⟨J,hi,hj⟩
    · rintro ⟨J,hi,hj⟩
      exact ⟨_,(classify_minimal hd E _).mpr ⟨J,hi,hj,rfl⟩⟩

end Kakeya

#print axioms Kakeya.delete_aux
#print axioms Kakeya.omissions
#print axioms Kakeya.choice_valid
#print axioms Kakeya.forced_choice
#print axioms Kakeya.choice_minimal
#print axioms Kakeya.all_minimal
#print axioms Kakeya.classify_minimal
#print axioms Kakeya.fixed_plane
