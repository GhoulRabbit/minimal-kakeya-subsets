import KakeyaBook

open Set Filter Topology

noncomputable section
namespace Kakeya

def thru (p : Pt) (f : ℝ) : Ln := (f,p.2-f*p.1)
def joining (p q : Pt) : ℝ := (p.2-q.2) / (p.1-q.1)

theorem on_thru (p : Pt) (f : ℝ) : On (thru p f) p := by
  change p.2 = f*p.1 + (p.2 - f*p.1)
  ring

theorem thru_avoids {p q : Pt} (hne : p ≠ q) {f : ℝ} (h : joining p q ≠ f) :
    ¬On (thru p f) q := by
  intro hq
  change q.2 = f*q.1 + (p.2-f*p.1) at hq
  have hd : p.1 - q.1 ≠ 0 := by
    intro he
    have eq := sub_eq_zero.mp he
    rw [eq] at hq
    exact hne (Prod.ext eq (by linarith only [hq]))
  exact h ((div_eq_iff hd).mpr (by linarith only [hq]))

theorem remote_mark {N m : ℕ} {p : Pt} (hN : p.1 + |p.2| < N)
    (hm : N ≤ m) {f : ℝ} (hf : f ∈ bank) : ¬On (thru p f) (mark m) := by
  intro hon
  change 0 = f*value m + (p.2 - f*p.1) at hon
  have hd : |p.2| < value m-p.1 := by
    unfold value
    linarith only [hN, (show (N:ℝ) ≤ m by exact_mod_cast hm)]
  have hp : 0 < value m-p.1 := lt_of_le_of_lt (abs_nonneg _) hd
  have hn := mul_le_mul_of_nonneg_right (bank_lower hf) hp.le
  linarith only [neg_le_abs p.2,hd,hp,hn,hon]

theorem usable {P : Pattern} {p : Pt} (hp : Needed P p) :
    ∃ s : ℝ, ∀ f ∈ bank, 1 ≤ |s-f| →
      p.2-f*p.1 ≠ 0 ∧ 1/(p.2-f*p.1) ∈ coords := by
  obtain ⟨hw,hy,l,⟨n,m,_,rfl⟩,hq⟩ := hp
  change p.2 = dir n*p.1 + -(dir n*value m) at hq
  rcases hw with hx | ⟨s,hs,he⟩
  · refine ⟨0,fun f _ _ => ?_⟩
    rw [hx,mul_zero,zero_add] at hq
    rw [hx,mul_zero,sub_zero]
    exact ⟨hy, hq.symm ▸ vert_mem m n⟩
  · refine ⟨s,fun f hf hfar => ?_⟩
    have hx : p.1 ≠ 0 := by intro hh; rw [hh,mul_zero] at he; exact hy he
    have hn : s-f ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hfar)
    rw [he]
    exact ⟨by rw [← sub_mul]; exact mul_ne_zero hn hx,
      cross_mem m n hs (bank_ok hf).1 hfar (by linarith only [he,hq])⟩

theorem fill_point {P : Pattern} (s : Book P) {p : Pt} (hp : Needed P p) :
    ∃ t : Book P, s ≤ t ∧ ∃ l ∈ t.g, On l p := by
  obtain ⟨a,ha⟩ := usable hp
  obtain ⟨N,hN⟩ := exists_nat_gt (p.1 + |p.2|)
  let avoid := s.d ∪ mark '' Iic N
  have hfin : avoid.Finite := s.df.union ((finite_Iic _).image _)
  have hb := (s.gf.image Prod.fst).union (hfin.image (joining p))
  obtain ⟨f,⟨hf,hfar⟩,hnew⟩ := ((many_far a).sdiff hb).nonempty
  have avoid_all : ∀ q ∈ avoid, ¬On (thru p f) q := by
    intro q hq
    have neq : p ≠ q := by
      rintro rfl
      rcases hq with hd | ⟨i,_,hm⟩
      · obtain ⟨l,hl,he⟩ := hp.2.2
        exact (s.out p hd).2.2 l hl he
      · exact hp.2.1 (by rw [←hm]; rfl)
    exact thru_avoids neq (fun h => hnew (Or.inr ⟨q,hq,h⟩))
  have hpmt : Permit (thru p f) := by
    obtain ⟨h0,hc⟩ := ha f hf hfar
    refine ⟨(bank_ok hf).1,(bank_ok hf).2,h0,hc,?_⟩
    intro i
    rcases le_total i N with hle | hle
    · exact avoid_all _ (Or.inr ⟨i,hle,rfl⟩)
    · exact remote_mark hN hle hf
  obtain ⟨t,st,ht⟩ := add_line s (thru p f) hpmt (fun h => hnew (Or.inl h))
    (fun q hq => avoid_all q (Or.inl hq))
  exact ⟨t,st,_,ht,on_thru p f⟩

end Kakeya

#print axioms Kakeya.on_thru
#print axioms Kakeya.thru_avoids
#print axioms Kakeya.remote_mark
#print axioms Kakeya.usable
#print axioms Kakeya.fill_point
