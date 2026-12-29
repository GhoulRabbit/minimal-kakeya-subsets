import KakeyaDirections
import Mathlib.Tactic.LinearCombination

open Set Filter Topology

noncomputable section
namespace Kakeya

/- Compactify intercepts b by passing to 1/b. Zero is harmless:
   it cannot satisfy u (y - f x) = 1 at any point. -/
def safe (x : ℝ) : ℝ := x / (max 1 |x|)^2

theorem safe_cont : Continuous safe := by
  unfold safe
  refine continuous_id.div (show Continuous (fun x : ℝ => (max 1 |x|)^2) by fun_prop) ?_
  intro x
  have hx : 0 < max (1:ℝ) |x| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact (pow_pos hx 2).ne'

theorem safe_eq {x : ℝ} (hx : 1 ≤ |x|) : safe x = 1 / x := by
  have h0 : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hx)
  rw [safe, max_eq_right hx, sq_abs]
  field_simp

def iVert (z : ℝ × ℝ) : ℝ := - z.1 * safe z.2

def iCross (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  z.1.1 * safe z.1.2 * (z.1.2 - z.2.1) * safe (z.2.1 - z.2.2)

def coords : Set ℝ :=
  keys 0 ∪ (iVert '' (keys 0 ×ˢ keys 1)) ∪
  (iCross '' ((keys 0 ×ˢ keys 1) ×ˢ (slopes ×ˢ slopes)))

theorem coords_compact : IsCompact coords := by
  have hv : Continuous iVert := by
    unfold iVert
    exact continuous_fst.neg.mul (safe_cont.comp continuous_snd)
  have hc : Continuous iCross := by
    unfold iCross
    have g : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => safe z.1.2) :=
      safe_cont.comp (continuous_snd.comp continuous_fst)
    have h : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => safe (z.2.1-z.2.2)) :=
      safe_cont.comp (show Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2.1-z.2.2) by fun_prop)
    exact Continuous.fun_mul (Continuous.fun_mul (Continuous.fun_mul
      (continuous_fst.comp continuous_fst) g)
      ((continuous_snd.comp continuous_fst).fun_sub (continuous_fst.comp continuous_snd))) h
  have q := (keys_compact 0).prod (keys_compact 1)
  exact ((keys_compact 0).union (q.image hv)).union
    ((q.prod (slopes_compact.prod slopes_compact)).image hc)

theorem coords_countable : coords.Countable := by
  have q := (keys_countable 0).prod (keys_countable 1)
  exact ((keys_countable 0).union (q.image _)).union
    ((q.prod (slopes_countable.prod slopes_countable)).image _)

theorem tick_mem (m : ℕ) : tick m ∈ keys 0 :=
  Or.inr ⟨m, by simp [drift]⟩

theorem default_mem (m : ℕ) : 1 / value m ∈ coords := Or.inl (Or.inl (tick_mem m))

theorem vert_mem (m n : ℕ) : 1 / (-(dir n * value m)) ∈ coords := by
  refine Or.inl (Or.inr ⟨(tick m,dir n), ⟨tick_mem m,dir_mem n⟩, ?_⟩)
  change -(1 / value m) * safe (dir n) = _
  rw [safe_eq (le_trans (dir_ge n) (le_abs_self _))]
  ring

theorem cross_mem (m n : ℕ) {s f x : ℝ} (hs : s ∈ slopes) (hf : f ∈ slopes)
    (hfar : 1 ≤ |s-f|) (hx : (dir n - s)*x = dir n*value m) :
    1 / (s*x - f*x) ∈ coords := by
  refine Or.inr ⟨((tick m,dir n),(s,f)),
    ⟨⟨tick_mem m,dir_mem n⟩,hs,hf⟩, ?_⟩
  change (1 / value m) * safe (dir n) * (dir n-s) * safe (s-f) = _
  have hsf : s - f ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hfar)
  have hv := value_pos m
  have hd := dir_pos n
  have hn : x ≠ 0 := by
    intro e
    rw [e,mul_zero] at hx
    exact (mul_pos hd hv).ne hx
  rw [safe_eq (le_trans (dir_ge n) (le_abs_self _)), safe_eq hfar, ← sub_mul]
  field_simp
  linear_combination hx

end Kakeya

#print axioms Kakeya.safe_cont
#print axioms Kakeya.safe_eq
#print axioms Kakeya.coords_compact
#print axioms Kakeya.coords_countable
#print axioms Kakeya.tick_mem
#print axioms Kakeya.default_mem
#print axioms Kakeya.vert_mem
#print axioms Kakeya.cross_mem
