import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp

open Set Filter Topology

noncomputable section
namespace Kakeya

/- Countable compact sets of directions, and two separated supplies of slopes. -/
abbrev Pt := ℝ × ℝ
abbrev Ln := ℝ × ℝ

def value (m : ℕ) : ℝ := m + 1
def mark (m : ℕ) : Pt := (value m, 0)
def tick (n : ℕ) : ℝ := 1 / value n
def drift (a : ℝ) (n : ℕ) : ℝ := a + tick n
def keys (a : ℝ) := insert a (Set.range (drift a))
def dir := drift 1
def specials := Set.range dir
def combine (a : ℝ) (z : ℝ × ℝ) := a + (z.1+z.2)/2
def grid (a : ℝ) := combine a '' (keys 0 ×ˢ keys 0)
def bank := grid 4 ∪ grid 7
def slopes := insert 0 (keys 1 ∪ bank)

theorem value_pos (m : ℕ) : 0 < value m := by unfold value; positivity

theorem value_inj : Function.Injective value := by
  intro n m h
  unfold value at h
  exact_mod_cast add_right_cancel h

theorem mark_inj : Function.Injective mark := by
  intro i j h
  exact value_inj (congrArg Prod.fst h)

theorem drift_inj (a : ℝ) : Function.Injective (drift a) := by
  intro m n h
  simp only [drift, tick, one_div, add_right_inj, inv_inj] at h
  exact value_inj h

theorem keys_compact (a : ℝ) : IsCompact (keys a) := by
  have h : Tendsto (tick) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have g : Tendsto (drift a) atTop (𝓝 a) := by
    simpa only [drift, add_zero] using tendsto_const_nhds (x := a) |>.add h
  exact g.isCompact_insert_range

theorem keys_countable (a : ℝ) : (keys a).Countable :=
  (countable_range _).insert _

theorem keys_infinite (a : ℝ) : (keys a).Infinite :=
  (infinite_range_of_injective (drift_inj a)).mono (subset_insert _ _)

theorem keys_bounds {a x : ℝ} (h : x ∈ keys a) : a ≤ x ∧ x ≤ a+1 := by
  rcases h with rfl | ⟨n,rfl⟩
  · exact ⟨le_rfl, by linarith⟩
  · have hv : 1 ≤ value n := by simp [value]
    unfold drift tick
    have hd := value_pos n
    exact ⟨le_add_of_nonneg_right (by positivity), by gcongr; exact (div_le_one hd).mpr hv⟩

theorem grid_compact (a : ℝ) : IsCompact (grid a) :=
  ((keys_compact 0).prod (keys_compact 0)).image
    (show Continuous (combine a) by unfold combine; fun_prop)

theorem grid_countable (a : ℝ) : (grid a).Countable :=
  ((keys_countable 0).prod (keys_countable 0)).image _

theorem grid_sub {a x : ℝ} (hx : x ∈ keys a) : x ∈ grid a := by
  have hn : x-a ∈ keys 0 := by
    rcases hx with rfl | ⟨n,rfl⟩
    · exact Or.inl (sub_self _)
    · exact Or.inr ⟨n, by simp [drift]⟩
  exact ⟨(x-a,x-a), ⟨hn,hn⟩, by unfold combine; dsimp; ring⟩

theorem grid_infinite (a : ℝ) : (grid a).Infinite :=
  (keys_infinite a).mono (fun _ => grid_sub)

theorem grid_bounds {a x : ℝ} (h : x ∈ grid a) : a ≤ x ∧ x ≤ a+1 := by
  obtain ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩ := h
  change a ≤ a+(y+z)/2 ∧ a+(y+z)/2 ≤ a+1
  have by' : 0 ≤ y ∧ y ≤ 0+1 := keys_bounds hy
  have bz : 0 ≤ z ∧ z ≤ 0+1 := keys_bounds hz
  constructor <;> linarith

theorem slopes_compact : IsCompact slopes :=
  ((keys_compact 1).union ((grid_compact 4).union (grid_compact 7))).insert _

theorem slopes_countable : slopes.Countable :=
  ((keys_countable 1).union ((grid_countable 4).union (grid_countable 7))).insert _

theorem slopes_nonneg {s : ℝ} (hs : s ∈ slopes) : 0 ≤ s := by
  rcases hs with rfl | h | h | h
  · exact le_rfl
  · linarith [(keys_bounds h).1]
  all_goals linarith [(grid_bounds h).1]

theorem slopes_le {s : ℝ} (hs : s ∈ slopes) : s ≤ 8 := by
  rcases hs with rfl | h | h | h
  · norm_num
  · linarith [(keys_bounds h).2]
  all_goals linarith [(grid_bounds h).2]

theorem dir_mem (n : ℕ) : dir n ∈ keys 1 := Or.inr ⟨n,rfl⟩

theorem dir_ge (n : ℕ) : 1 ≤ dir n := (keys_bounds (dir_mem n)).1
theorem dir_pos (n : ℕ) : 0 < dir n := lt_of_lt_of_le zero_lt_one (dir_ge n)

theorem dir_slope (n : ℕ) : dir n ∈ slopes := Or.inr (Or.inl (dir_mem n))

theorem bank_lower {f : ℝ} (h : f ∈ bank) : 4 ≤ f := by
  rcases h with h | h
  · exact (grid_bounds h).1
  · linarith [(grid_bounds h).1]

theorem bank_ok {f : ℝ} (h : f ∈ bank) : f ∈ slopes ∧ f ∉ specials := by
  refine ⟨Or.inr (Or.inr h), ?_⟩
  rintro ⟨n,rfl⟩
  linarith [bank_lower h, (keys_bounds (dir_mem n)).2]

theorem many_far (s : ℝ) : {f ∈ bank | 1 ≤ |s-f|}.Infinite := by
  by_cases h : 6 ≤ s
  · apply (grid_infinite 4).mono
    intro f hf
    exact ⟨Or.inl hf, le_trans (by linarith [(grid_bounds hf).2]) (le_abs_self _)⟩
  · apply (grid_infinite 7).mono
    intro f hf
    exact ⟨Or.inr hf, le_trans (by linarith [(grid_bounds hf).1]) (neg_le_abs _)⟩

end Kakeya

#print axioms Kakeya.value_pos
#print axioms Kakeya.value_inj
#print axioms Kakeya.mark_inj
#print axioms Kakeya.drift_inj
#print axioms Kakeya.keys_compact
#print axioms Kakeya.keys_countable
#print axioms Kakeya.keys_infinite
#print axioms Kakeya.keys_bounds
#print axioms Kakeya.grid_compact
#print axioms Kakeya.grid_countable
#print axioms Kakeya.grid_sub
#print axioms Kakeya.grid_infinite
#print axioms Kakeya.grid_bounds
#print axioms Kakeya.slopes_compact
#print axioms Kakeya.slopes_countable
#print axioms Kakeya.slopes_nonneg
#print axioms Kakeya.slopes_le
#print axioms Kakeya.dir_mem
#print axioms Kakeya.dir_ge
#print axioms Kakeya.dir_pos
#print axioms Kakeya.dir_slope
#print axioms Kakeya.bank_lower
#print axioms Kakeya.bank_ok
#print axioms Kakeya.many_far
