import KakeyaThreshold

open Set Filter Topology

noncomputable section
namespace Kakeya

def busy (A : Set Pt) : Set Ln :=
  ⋃ a ∈ bad A, (fun b => (a,b)) '' fibers A a

def joints (A : Set Pt) : Set Pt :=
  {p | ∃ l ∈ busy A, ∃ k ∈ busy A, l.1 ≠ k.1 ∧ On l p ∧ On k p}

theorem mem_busy {A : Set Pt} {a b : ℝ} (h : a ∈ bad A) (hl : Whole A (a,b)) :
    (a,b) ∈ busy A :=
  mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨h,b,hl,rfl⟩⟩

theorem joints_small {A : Set Pt} (h : (bad A).Countable)
    (hc : ∀ a, (fibers A a).Countable) : (joints A).Countable := by
  have hm : (busy A).Countable := h.biUnion fun a _ => (hc a).image _
  apply ((hm.prod hm).image (fun z => crossing z.1 z.2)).mono
  rintro p ⟨⟨a,b⟩,ha,⟨c,d⟩,hc',hne,hl,hk⟩
  exact ⟨((a,b),(c,d)),⟨ha,hc'⟩,cross_eq hl hk (Or.inr (Ne.symm hne))⟩

theorem has_up {A B : Set Pt} (h : HasLines A) (sub : A ⊆ B) : HasLines B := by
  intro a
  obtain ⟨b,hb⟩ := h a
  exact ⟨b,fun x => sub (hb x)⟩

/- If the crossings in a Kakeya subset are all essential there, two
   rounds of minimization leave no further dispensable points. -/
theorem rigid_joints {A Z : Set Pt} (hz : HasLines Z) (sub : Z ⊆ A)
    (rigid : ∀ p ∈ joints A, p ∈ Z → ¬HasLines (Z \ {p})) : ContainsMinimal A := by
  obtain ⟨f,B,hb,br,hf,h1⟩ := pin_list hz (fun _ => 0)
  obtain ⟨g,Y,hy,yr,hg,h2⟩ := pin_list br f
  refine ⟨Y,hy.trans (hb.trans sub),yr,?_⟩
  intro D hd hr
  refine Subset.antisymm hd ?_
  intro p hp
  by_contra hpd
  obtain ⟨a,ha,hp1⟩ := h1 D (hd.trans hy) hr p ⟨hy hp,hpd⟩
  obtain ⟨c,hc,hp2⟩ := h2 D hd hr p ⟨hp,hpd⟩
  have hne : a ≠ c := by
    rintro rfl
    change p.2 = a*p.1+f a at hp1
    change p.2 = a*p.1+g a at hp2
    exact (hg a hc).1 (by linarith only [hp1,hp2])
  have hot : p ∈ joints A :=
    ⟨_,mem_busy (fewer_bad sub ha) (Whole.up (hf a ha).2 sub),
      _,mem_busy (fewer_bad (hb.trans sub) hc) (Whole.up (hg c hc).2 (hb.trans sub)),
      hne,hp1,hp2⟩
  apply rigid p hot (hb (hy hp))
  exact has_up hr fun q hq =>
    ⟨hb (hy (hd hq)),fun e => hpd ((show q = p from e) ▸ hq)⟩

theorem block_at {A B : Set Pt} (hm : ∀ C ⊆ B, HasLines C → C = B)
    (hc : ∀ a, (fibers A a).Countable) (p : Pt) :
    ∃ D : Set Pt, D.Countable ∧ Disjoint D B ∧ (p ∈ D ∨ ¬ HasLines ((A \ D) \ {p})) := by
  have fail : ¬HasLines (B \ {p}) ∨ p ∉ B := by
    by_cases h : p ∈ B
    · left
      intro hr
      have eq := hm _ Set.sdiff_subset hr
      have hp : p ∈ B \ {p} := eq.symm ▸ h
      exact hp.2 rfl
    exact Or.inr h
  rcases fail with h | hout
  · rw [hasLines_iff] at h
    push Not at h
    obtain ⟨a,ha⟩ := h
    have badline : ∀ b : ↥(fibers A a), ∃ q, On (a,b.val) q ∧ q ∉ B \ {p} := by
      intro b
      by_contra! hh
      exact ha b (fun q hq => hh q hq)
    choose u hu using badline
    have := (hc a).to_subtype
    refine ⟨range u \ B,(countable_range _).mono Set.sdiff_subset,disjoint_sdiff_left,Or.inr ?_⟩
    intro hz
    obtain ⟨b,hl⟩ := (hasLines_iff _).mp hz a
    let k : ↥(fibers A a) := ⟨b,fun q hq => (hl q hq).1.1⟩
    have hq := hl _ (hu k).1
    exact (hu k).2 ⟨Classical.byContradiction fun x => hq.1.2 ⟨⟨k,rfl⟩,x⟩,hq.2⟩
  exact ⟨{p},countable_singleton _,Set.disjoint_singleton_left.mpr hout,Or.inl rfl⟩

/- A countable certificate, with its exact universal test. The omitted
   set need not be disjoint from the complement of A. -/
theorem certificate {A : Set Pt} (h : (bad A).Countable)
    (hc : ∀ a, (fibers A a).Countable) :
    ContainsMinimal A ↔ ∃ D : Set Pt, D.Countable ∧ HasLines (A \ D) ∧
      ∀ p ∈ joints A, p ∈ A \ D → ¬HasLines ((A \ D) \ {p}) := by
  constructor
  · rintro ⟨B,sub,hb,hm⟩
    choose d hd using block_at (A := A) hm hc
    let D := ⋃ p ∈ joints A, d p
    have avoid : B ⊆ A \ D := by
      intro q hq
      refine ⟨sub hq,?_⟩
      intro hq'
      obtain ⟨p,hj,hpq⟩ := mem_iUnion₂.mp hq'
      exact disjoint_left.mp (hd p).2.1 hpq hq
    refine ⟨D,(joints_small h hc).biUnion (fun p _ => (hd p).1),has_up hb avoid,?_⟩
    intro p hp hv hr
    have ss : d p ⊆ D := fun _ hq => mem_iUnion₂.mpr ⟨p,hp,hq⟩
    rcases (hd p).2.2 with hpd|hbad
    · exact hv.2 (ss hpd)
    exact hbad (has_up hr fun _ hq => ⟨⟨hq.1.1,fun hd' => hq.1.2 (ss hd')⟩,hq.2⟩)
  rintro ⟨D,_,hs,he⟩
  exact rigid_joints hs Set.sdiff_subset he

end Kakeya

#print axioms Kakeya.mem_busy
#print axioms Kakeya.joints_small
#print axioms Kakeya.has_up
#print axioms Kakeya.rigid_joints
#print axioms Kakeya.block_at
#print axioms Kakeya.certificate
