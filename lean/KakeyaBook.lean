import KakeyaLocus

open Set Filter Topology

noncomputable section
namespace Kakeya

/- A countable incidence pattern with no local finiteness assumption. -/
abbrev Pattern := ℕ → ℕ → Prop

def Intended (P : Pattern) (l : Ln) : Prop :=
  ∃ n m, P n m ∧ l = wish n m

def Needed (P : Pattern) (p : Pt) : Prop :=
  p ∈ wall ∧ p.2 ≠ 0 ∧ ∃ l, Intended P l ∧ On l p

def Spare (P : Pattern) (p : Pt) : Prop :=
  p ∈ wall ∧ p.2 ≠ 0 ∧ ∀ l, Intended P l → ¬On l p

def Permit (l : Ln) : Prop :=
  l.1 ∈ slopes ∧ l.1 ∉ specials ∧ l.2 ≠ 0 ∧ 1/l.2 ∈ coords ∧
    ∀ m, ¬On l (mark m)

def Avoid (g : Set Ln) (d : Set Pt) : Prop :=
  ∀ l ∈ g, ∀ p ∈ d, ¬On l p

def Single (g : Set Ln) : Prop :=
  ∀ l ∈ g, ∀ k ∈ g, l.1 = k.1 → l = k

structure Book (P : Pattern) where
  g : Set Ln
  d : Set Pt
  gf : g.Finite
  df : d.Finite
  ok : ∀ l ∈ g, Permit l
  out : ∀ p ∈ d, Spare P p
  keep : Avoid g d
  once : Single g

variable {P : Pattern}

def blank (P : Pattern) : Book P where
  g := ∅
  d := ∅
  gf := finite_empty
  df := finite_empty
  ok := by simp
  out := by simp
  keep := by simp [Avoid]
  once := by simp [Single]

instance : Preorder (Book P) where
  le s t := s.g ⊆ t.g ∧ s.d ⊆ t.d
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem add_line (s : Book P) (l : Ln) (good : Permit l)
    (fresh : l.1 ∉ Prod.fst '' s.g) (safeAt : ∀ p ∈ s.d, ¬On l p) :
    ∃ t : Book P, s ≤ t ∧ l ∈ t.g := by
  have uniq : Single (insert l s.g) := by
    rintro a (rfl|ha) b (rfl|hb) h
    · rfl
    · exact False.elim (fresh ⟨b,hb,h.symm⟩)
    · exact False.elim (fresh ⟨a,ha,h⟩)
    exact s.once a ha b hb h
  have freely : Avoid (insert l s.g) s.d := by
    rintro a (rfl|ha)
    · exact safeAt
    · exact s.keep a ha
  have ok : ∀ a ∈ insert l s.g, Permit a := by
    rintro a (rfl|ha)
    · exact good
    · exact s.ok a ha
  exact ⟨⟨insert l s.g, s.d, s.gf.insert l, s.df, ok, s.out, freely, uniq⟩,
    ⟨subset_insert _ _, Subset.rfl⟩, mem_insert _ _⟩

theorem add_gap (s : Book P) (p : Pt) (hp : Spare P p)
    (free : ∀ l ∈ s.g, ¬On l p) :
    ∃ t : Book P, s ≤ t ∧ p ∈ t.d := by
  have avoid : Avoid s.g (insert p s.d) := by
    rintro l h q (rfl|hq)
    · exact free l h
    exact s.keep l h q hq
  have hg : ∀ q ∈ insert p s.d, Spare P q := by
    rintro q (rfl|hq)
    · exact hp
    exact s.out q hq
  exact ⟨⟨s.g,insert p s.d, s.gf,s.df.insert p,s.ok,hg,avoid,s.once⟩,
    ⟨Subset.rfl,subset_insert _ _⟩,mem_insert _ _⟩

theorem fill_direction (s : Book P) {f : ℝ} (hf : f ∈ slopes) (hnot : f ∉ specials) :
    ∃ t : Book P, s ≤ t ∧ f ∈ Prod.fst '' t.g := by
  by_cases h : f ∈ Prod.fst '' s.g
  · exact ⟨s,le_rfl,h⟩
  obtain ⟨u,hu⟩ := (s.df.image (fun p => p.2-f*p.1)).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt u
  have hpen : Permit (f,value m) := by
    refine ⟨hf,hnot,(value_pos m).ne',default_mem m, ?_⟩
    intro i e
    change 0 = f*value i + value m at e
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (slopes_nonneg hf) (value_pos i).le) (value_pos m)).ne e
  have hp : ∀ p ∈ s.d, ¬On (f,value m) p := by
    intro p hd hq
    change p.2 = f*p.1+value m at hq
    have hl : p.2-f*p.1 ≤ u := hu ⟨p,hd,rfl⟩
    unfold value at hq
    linarith only [hl,hq,hm]
  obtain ⟨t,st,fg⟩ := add_line s (f,value m) hpen h hp
  exact ⟨t,st,(f,value m),fg,rfl⟩

end Kakeya

#print axioms Kakeya.add_line
#print axioms Kakeya.add_gap
#print axioms Kakeya.fill_direction
