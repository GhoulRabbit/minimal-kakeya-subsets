import KakeyaMinimal

open Set Filter Topology

noncomputable section
namespace Kakeya

/- Minimize while holding one specified line fixed at each direction
   where the current multiplicity is infinite. -/
def bad (A : Set Pt) := {a : ℝ | (fibers A a).Infinite}

def pinned (A : Set Pt) (L : Set Ln) :=
  {B : Set Pt | B ⊆ A ∧ HasLines B ∧ ∀ l ∈ L, Whole B l}

theorem fiber_chain {A : Set Pt} {L : Set Ln}
    (protect : ∀ a ∈ bad A, ∃ b, (a,b) ∈ L)
    {c : Set (Set Pt)} (hc : c ⊆ pinned A L)
    (chain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : HasLines (⋂₀ c) := by
  rw [hasLines_iff]
  intro a
  by_cases h : (fibers A a).Finite
  · let f := fun B : Set Pt => fibers B a
    have mono : Monotone f := fun _ _ sub _ hl => Whole.up hl sub
    have fin : (f '' c).Finite := by
      apply h.powerset.subset
      rintro D ⟨B,hB,rfl⟩
      exact mono (hc hB).1
    obtain ⟨_,⟨B,hB,rfl⟩,low⟩ := fin.exists_minimal_wrt id _ (hne.image f)
    obtain ⟨b,hb⟩ := (hasLines_iff B).mp (hc hB).2.1 a
    refine ⟨b,fun p hp => Set.mem_sInter.mpr ?_⟩
    intro C hC
    have sub : f B ⊆ f C := by
      rcases chain.total hB hC with he | he
      · exact mono he
      exact (show f B = f C from low _ ⟨C,hC,rfl⟩ (mono he)).subset
    exact (show Whole C (a,b) from sub hb) p hp
  obtain ⟨b,hl⟩ := protect a h
  exact ⟨b,fun p hp => mem_sInter.mpr (fun _ hb => (hc hb).2.2 _ hl p hp)⟩

theorem inside_pins {A : Set Pt} (ha : HasLines A) (L : Set Ln)
    (inA : ∀ l ∈ L, Whole A l) (protect : ∀ a ∈ bad A, ∃ b, (a,b) ∈ L) :
    ∃ B ⊆ A, HasLines B ∧ ∀ C ⊆ B, HasLines C →
      ∀ p ∈ B \ C, ∃ l ∈ L, On l p := by
  have lb : ∀ c ⊆ pinned A L, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ D ∈ pinned A L, ∀ C ∈ c, D ⊆ C := by
    intro c hc chain hne
    obtain ⟨B,hB⟩ := hne
    refine ⟨⋂₀ c,⟨(sInter_subset_of_mem hB).trans (hc hB).1,
      fiber_chain protect hc chain ⟨B,hB⟩,?_⟩,fun _ he => sInter_subset_of_mem he⟩
    exact fun l hl p hp => mem_sInter.mpr (fun _ h => (hc h).2.2 l hl p hp)
  obtain ⟨B,sub,hB⟩ := zorn_superset_nonempty (pinned A L) lb A ⟨Subset.rfl,ha,inA⟩
  refine ⟨B,sub,hB.prop.2.1,?_⟩
  rintro C hC hc p ⟨hp,hpc⟩
  by_contra h
  have sm : C ⊆ B \ {p} := by
    intro q hq
    exact ⟨hC hq,fun e => hpc ((show q = p from e) ▸ hq)⟩
  have hb : B \ {p} ∈ pinned A L := by
    refine ⟨diff_subset.trans sub,?_,?_⟩
    · intro a
      obtain ⟨b,he⟩ := hc a
      exact ⟨b,fun x => sm (he x)⟩
    · intro l hl q e
      exact ⟨hB.prop.2.2 l hl q e,fun he => h ⟨l,hl,(show q = p from he) ▸ e⟩⟩
  have eq := hB.eq_of_le hb diff_subset
  have hm : p ∈ B \ {p} := eq.symm ▸ hp
  exact hm.2 rfl

theorem pin_list {A : Set Pt} (ha : HasLines A) (avoid : ℝ → ℝ) :
    ∃ (f : ℝ → ℝ) (B : Set Pt), B ⊆ A ∧ HasLines B ∧
      (∀ a ∈ bad A, f a ≠ avoid a ∧ Whole A (a,f a)) ∧
      ∀ C ⊆ B, HasLines C → ∀ p ∈ B \ C, ∃ a ∈ bad A, On (a,f a) p := by
  have pick : ∀ a : ℝ, ∃ b, a ∈ bad A → b ∈ fibers A a ∧ b ≠ avoid a := by
    intro a
    by_cases h : a ∈ bad A
    · have hinf : (fibers A a).Infinite := h
      obtain ⟨b,hb⟩ := (hinf.diff (finite_singleton (avoid a))).nonempty
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose f hf using pick
  let L := (fun a => (a,f a)) '' (bad A)
  have hl : ∀ l ∈ L, Whole A l := by
    rintro _ ⟨a,h,rfl⟩
    exact (hf a h).1
  obtain ⟨B,sub,hb,hc⟩ := inside_pins ha L hl (fun a he => ⟨_,a,he,rfl⟩)
  refine ⟨f,B,sub,hb,fun a h => ⟨(hf a h).2,(hf a h).1⟩,?_⟩
  intro C hC hr p hp
  obtain ⟨_,⟨a,h,rfl⟩,hon⟩ := hc C hC hr p hp
  exact ⟨a,h,hon⟩

end Kakeya

#print axioms Kakeya.fiber_chain
#print axioms Kakeya.inside_pins
#print axioms Kakeya.pin_list
