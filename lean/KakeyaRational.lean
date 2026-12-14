import KakeyaReduction

open Set Filter Topology

noncomputable section
namespace Kakeya

/- The simultaneous countable closed exceptional sets are rational. -/
def RatVal (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x

theorem RatVal.ofNat (k : ℕ) : RatVal (k:ℝ) :=
  ⟨k, by simp⟩

theorem rat0 : RatVal 0 := ⟨0,by simp⟩
theorem rat1 : RatVal 1 := ⟨1,by simp⟩

theorem RatVal.add {x y} (hx : RatVal x) (hy : RatVal y) : RatVal (x+y) := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨s+t,by simp⟩

theorem RatVal.sub {x y} (hx : RatVal x) (hy : RatVal y) : RatVal (x-y) := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨s-t,by simp⟩

theorem RatVal.mul {x y} (hx : RatVal x) (hy : RatVal y) : RatVal (x*y) := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨s*t,by simp⟩

theorem RatVal.div {x y} (hx : RatVal x) (hy : RatVal y) : RatVal (x/y) := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  exact ⟨s/t,by simp⟩

theorem RatVal.neg {x} (hx : RatVal x) : RatVal (-x) := by
  simpa only [zero_sub] using rat0.sub hx

theorem RatVal.safe {x} (hx : RatVal x) : RatVal (safe x) := by
  by_cases h : 1 ≤ |x|
  · rw [safe_eq h]
    exact rat1.div hx
  · simpa [Kakeya.safe,max_eq_left (le_of_not_ge h)] using hx

theorem rat_keys {a x} (ha : RatVal a) (h : x ∈ keys a) : RatVal x := by
  rcases h with rfl|⟨n,rfl⟩
  · exact ha
  exact ha.add (rat1.div ((RatVal.ofNat n).add rat1))

theorem rat_grid {a x} (ha : RatVal a) (h : x ∈ grid a) : RatVal x := by
  obtain ⟨z,⟨hl,hr⟩,rfl⟩ := h
  exact ha.add (((rat_keys rat0 hl).add (rat_keys rat0 hr)).div ⟨2,by norm_num⟩)

theorem rat_slope {x} (h : x ∈ slopes) : RatVal x := by
  rcases h with rfl|h|h|h
  · exact rat0
  · exact rat_keys rat1 h
  · exact rat_grid ⟨4,by norm_num⟩ h
  exact rat_grid ⟨7,by norm_num⟩ h

theorem rat_coord {x} (h : x ∈ coords) : RatVal x := by
  rcases h with (h|⟨z,⟨a,b⟩,rfl⟩)|⟨z,⟨⟨a,b⟩,c,d⟩,rfl⟩
  · exact rat_keys rat0 h
  · exact (rat_keys rat0 a).neg.mul (rat_keys rat1 b).safe
  have hv := rat_keys rat0 a
  have hc := rat_keys rat1 b
  have hs := rat_slope c
  have hf := rat_slope d
  exact ((hv.mul hc.safe).mul (hc.sub hs)).mul (hs.sub hf).safe

theorem rational_points {p : Pt} (hp : p ∈ cage) : RatVal p.1 ∧ RatVal p.2 := by
  rcases hp with rfl|⟨hw,f,hf,u,hu,e⟩
  · exact ⟨rat0,rat0⟩
  have hnu : u ≠ 0 := by intro h; rw [h,zero_mul] at e; exact zero_ne_one e
  have hb := rat1.div (rat_coord hu)
  have hy : p.2 - f*p.1 = 1/u := (eq_div_iff hnu).mpr (by rwa [mul_comm])
  have hfr := rat_slope hf
  rcases hw with hx|⟨s,hs,hx⟩
  · rw [hx,mul_zero,sub_zero] at hy
    rw [hx,hy]
    exact ⟨rat0,hb⟩
  have hsf : s-f ≠ 0 := by
    intro h
    rw [hx,sub_eq_zero.mp h,sub_self,mul_zero] at e
    exact zero_ne_one e
  have he : p.1 = (1/u)/(s-f) := (eq_div_iff hsf).mpr (by linarith only [hx,hy])
  have rx : RatVal p.1 := he.symm ▸ hb.div ((rat_slope hs).sub hfr)
  exact ⟨rx,by rw [hx]; exact (rat_slope hs).mul rx⟩

theorem rational_parameters {l : Ln} (h : l ∈ enclosure) : RatVal l.1 ∧ RatVal l.2 := by
  obtain ⟨hf,u,hu,e⟩ := h
  have hn : u ≠ 0 := by intro he; rw [he,zero_mul] at e; exact zero_ne_one e
  have eq : l.2 = 1/u := (eq_div_iff hn).mpr (by rw [mul_comm,e])
  exact ⟨rat_slope hf,eq.symm ▸ rat1.div (rat_coord hu)⟩

end Kakeya

#print axioms Kakeya.RatVal.ofNat
#print axioms Kakeya.rat0
#print axioms Kakeya.rat1
#print axioms Kakeya.RatVal.add
#print axioms Kakeya.RatVal.sub
#print axioms Kakeya.RatVal.mul
#print axioms Kakeya.RatVal.div
#print axioms Kakeya.RatVal.neg
#print axioms Kakeya.RatVal.safe
#print axioms Kakeya.rat_keys
#print axioms Kakeya.rat_grid
#print axioms Kakeya.rat_slope
#print axioms Kakeya.rat_coord
#print axioms Kakeya.rational_points
#print axioms Kakeya.rational_parameters
