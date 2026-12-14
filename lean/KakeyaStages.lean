import KakeyaExclude

open Set Filter Topology

noncomputable section
namespace Kakeya

/- An increasing sequence meets all three lists of requirements.
   The single sequence and its protected gaps work for all subsets of marks. -/
variable {P : Pattern}

structure Done (P : Pattern) (G : Set Ln) : Prop where
  ok : ∀ l ∈ G, Permit l
  once : Single G
  fill : ∀ s ∈ slopes, s ∉ specials → s ∈ Prod.fst '' G
  cover : ∀ p, Needed P p → ∃ l ∈ G, On l p
  guard : ∀ l ∈ suspects, l.2 ≠ 0 → ¬Intended P l →
    l ∈ G ∨ ∃ p, On l p ∧ Spare P p ∧ ∀ k ∈ G, ¬On k p

def Task (b : Book P) (f : ℝ) (p : Pt) (l : Ln) : Prop :=
  (f ∉ specials → f ∈ Prod.fst '' b.g) ∧
  (Needed P p → ∃ k ∈ b.g, On k p) ∧
  (l.2 ≠ 0 → ¬Intended P l → l ∈ b.g ∨ ∃ q ∈ b.d, On l q)

theorem perform (b : Book P) {f : ℝ} (hf : f ∈ slopes) (p : Pt) (l : Ln) :
    ∃ t : Book P, b ≤ t ∧ Task t f p l := by
  have step : ∃ s : Book P, b ≤ s ∧ (f ∉ specials → f ∈ Prod.fst '' s.g) := by
    by_cases h : f ∈ specials
    · exact ⟨b,le_rfl,fun hn => (hn h).elim⟩
    obtain ⟨s,bs,hs⟩ := fill_direction b hf h
    exact ⟨s,bs,fun _ => hs⟩
  obtain ⟨s,bs,hs⟩ := step
  have step' : ∃ u : Book P, s ≤ u ∧ (Needed P p → ∃ k ∈ u.g, On k p) := by
    by_cases hp : Needed P p
    · obtain ⟨u,su,hu⟩ := fill_point s hp
      exact ⟨u,su,fun _ => hu⟩
    exact ⟨s,le_rfl,fun h => (hp h).elim⟩
  obtain ⟨u,su,hu⟩ := step'
  obtain ⟨t,ut,ht⟩ := exclude_line u l
  refine ⟨t, (bs.trans su).trans ut, ?_, ?_,ht⟩
  · exact fun hn => image_subset _ (su.trans ut).1 (hs hn)
  · intro h
    obtain ⟨k,hk,e⟩ := hu h
    exact ⟨k,ut.1 hk,e⟩

theorem stages (P : Pattern) : ∃ G, Done P G := by
  have hzero : ((0,0) : Pt) ∈ cage := Or.inl rfl
  obtain ⟨f,hf⟩ := slopes_countable.exists_eq_range ⟨0,Or.inl rfl⟩
  obtain ⟨p,hp⟩ := cage_countable.exists_eq_range ⟨_,hzero⟩
  obtain ⟨l,hl⟩ := suspects_countable.exists_eq_range ⟨_,⟨((0,0),(0,0)),⟨hzero,hzero⟩,rfl⟩⟩
  have get : ∀ (n : ℕ) (b : Book P), ∃ t : Book P, b ≤ t ∧ Task t (f n) (p n) (l n) :=
    fun n b => perform b (show f n ∈ slopes by rw [hf]; exact mem_range_self n) _ _
  choose next hnext using get
  let run : ℕ → Book P := Nat.rec (blank P) next
  have grows : Monotone run :=
    monotone_nat_of_le_succ (fun n => (hnext n (run n)).1)
  have meets (n : ℕ) : Task (run (n+1)) (f n) (p n) (l n) := (hnext n (run n)).2
  let G := {k | ∃ n, k ∈ (run n).g}
  refine ⟨G,?_,?_,?_,?_,?_⟩
  · rintro k ⟨n,hn⟩
    exact (run n).ok k hn
  · rintro a ⟨n,ha⟩ b ⟨m,hb⟩
    exact (run (max n m)).once a ((grows (le_max_left _ _)).1 ha)
      b ((grows (le_max_right _ _)).1 hb)
  · intro a ha he
    rw [hf] at ha
    obtain ⟨n,rfl⟩ := ha
    obtain ⟨k,hk,h⟩ := (meets n).1 he
    exact ⟨k,⟨n+1,hk⟩,h⟩
  · intro q h
    have hc : q ∈ cage := by
      obtain ⟨k,⟨i,j,_,rfl⟩,e⟩ := h.2.2
      exact wish_caged h.1 e
    rw [hp] at hc
    obtain ⟨n,rfl⟩ := hc
    obtain ⟨k,hk,e⟩ := (meets n).2.1 h
    exact ⟨k,⟨n+1,hk⟩,e⟩
  · intro k hk hb ht
    rw [hl] at hk
    obtain ⟨n,rfl⟩ := hk
    rcases (meets n).2.2 hb ht with h | ⟨q,hq,e⟩
    · exact Or.inl ⟨n+1,h⟩
    refine Or.inr ⟨q,e,(run (n+1)).out q hq,?_⟩
    rintro z ⟨m,hz⟩
    exact (run (max m (n+1))).keep z ((grows (le_max_left _ _)).1 hz)
      q ((grows (le_max_right _ _)).2 hq)

end Kakeya

#print axioms Kakeya.perform
#print axioms Kakeya.stages
