import KakeyaPins

open Set Filter Topology

noncomputable section
namespace Kakeya

/- The two passes leave at most one dispensable point for each
   ordered pair of distinct exceptional slopes. -/
def crossing (l k : Ln) : Pt :=
  let x := (k.2 - l.2)/(l.1-k.1)
  (x,l.1*x+l.2)

theorem cross_eq {p : Pt} {a b c d : ℝ}
    (h : On (a,b) p) (k : On (c,d) p) (hne : d ≠ b ∨ c ≠ a) :
    crossing (a,b) (c,d) = p := by
  change p.2 = a*p.1+b at h
  change p.2 = c*p.1+d at k
  have hn : a-c ≠ 0 := by
    intro he
    have e := sub_eq_zero.mp he
    rw [e] at h
    rcases hne with h1|h2
    · exact h1 (by linarith only [h,k])
    exact h2 e.symm
  have eq : (d-b)/(a-c) = p.1 := (div_eq_iff hn).mpr (by linarith only [h,k])
  change ((d-b)/(a-c),a*((d-b)/(a-c))+b) = p
  rw [eq,←h]

theorem fewer_bad {A B : Set Pt} (sub : B ⊆ A) : bad B ⊆ bad A := by
  intro a h
  exact (show (fibers B a).Infinite from h).mono
    (show fibers B a ⊆ fibers A a from fun _ hl => Whole.up hl sub)

theorem two_rounds {A : Set Pt} (ha : HasLines A) :
    ∃ Z ⊆ A, HasLines Z ∧ ∃ t : (ℝ × ℝ) → Pt,
      ∀ D ⊆ Z, HasLines D → Z \ D ⊆ t '' ((bad A ×ˢ bad A) \ {r | r.1 = r.2}) := by
  obtain ⟨f,B,hb,br,_,h1⟩ := pin_list ha (fun _ => 0)
  obtain ⟨g,Z,hz,zr,avoid,h2⟩ := pin_list br f
  let t := fun r : ℝ × ℝ => crossing (r.1,f r.1) (r.2,g r.2)
  refine ⟨Z,hz.trans hb,zr,t,?_⟩
  intro D hs rich p hp
  obtain ⟨a,ha',hp1⟩ := h1 D (hs.trans hz) rich p ⟨hz hp.1,hp.2⟩
  obtain ⟨c,hc,hp2⟩ := h2 D hs rich p hp
  have ne : a ≠ c := by
    rintro rfl
    change p.2 = a*p.1+f a at hp1
    change p.2 = a*p.1+g a at hp2
    exact (avoid a hc).1 (by linarith only [hp1,hp2])
  exact ⟨(a,c),⟨⟨ha',fewer_bad hb hc⟩,ne⟩,cross_eq hp1 hp2 (Or.inr ne.symm)⟩

theorem finite_remainder {A : Set Pt} (ha : HasLines A) {F : Set Pt} (hf : F.Finite)
    (bound : ∀ B ⊆ A, HasLines B → A \ B ⊆ F) : ContainsMinimal A := by
  let S := {B | B ⊆ A ∧ HasLines B}
  have small : S.Finite := by
    apply (hf.powerset.image (fun D => A \ D)).subset
    intro B h
    have hb : B ⊆ A := h.1
    refine ⟨A \ B,bound B hb h.2,?_⟩
    ext p
    change (p ∈ A ∧ ¬ (p ∈ A ∧ p ∉ B)) ↔ p ∈ B
    exact ⟨fun e => Classical.byContradiction fun h' => e.2 ⟨e.1,h'⟩,
      fun e => ⟨hb e,fun z => z.2 e⟩⟩
  obtain ⟨B,hB,low⟩ := small.isPWO.exists_minimal ⟨A,Subset.rfl,ha⟩
  exact ⟨B,hB.1,hB.2,fun C sub h => Subset.antisymm sub (low ⟨sub.trans hB.1,h⟩ sub)⟩

theorem finitely_many_infinite_directions {A : Set (ℝ × ℝ)}
    (ha : ∀ a : ℝ, ∃ b : ℝ, ∀ x : ℝ, (x,a*x+b) ∈ A)
    (hf : {a : ℝ | {b : ℝ | ∀ x : ℝ, (x,a*x+b) ∈ A}.Infinite}.Finite) :
    ∃ B ⊆ A, HasLines B ∧ ∀ C ⊆ B, HasLines C → C = B := by
  have small : (bad A).Finite := by
    apply hf.subset
    intro a h
    exact (show (fibers A a).Infinite from h).mono
      (show fibers A a ⊆ {b : ℝ | ∀ x : ℝ, (x,a*x+b) ∈ A}
        from fun _ hl x => hl _ rfl)
  obtain ⟨Z,sub,hz,t,ht⟩ := two_rounds (A := A) ha
  have fin := (((small.prod small).subset (sdiff_subset (t := {r : ℝ × ℝ | r.1 = r.2}))).image t)
  obtain ⟨B,hB,hr,hm⟩ := finite_remainder hz fin ht
  exact ⟨B,hB.trans sub,hr,hm⟩

end Kakeya

#print axioms Kakeya.cross_eq
#print axioms Kakeya.fewer_bad
#print axioms Kakeya.two_rounds
#print axioms Kakeya.finite_remainder
#print axioms Kakeya.finitely_many_infinite_directions
