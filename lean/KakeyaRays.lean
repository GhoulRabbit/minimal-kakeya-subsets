import KakeyaFill

open Set Filter Topology

noncomputable section
namespace Kakeya

def forbidden (l k : Ln) : ℝ :=
  (l.1*k.2 - k.1*l.2) / (k.2 - l.2)

/- One fixed vertex now has countably many possible lines. After taking
   reciprocals, their forbidden radial directions form a convergent sequence,
   even in the parallel and zero-denominator cases. -/
def pole (l : Ln) (m : ℕ) : ℝ :=
  (value m + l.2) / (l.1*value m + l.2)

theorem reciprocal (l : Ln) (m n : ℕ) :
    (forbidden l (wish n m))⁻¹ =
      (value m + l.2 / dir n) / (l.1*value m + l.2) := by
  change ((l.1 * (-(dir n * value m)) - dir n*l.2) / (-(dir n * value m) - l.2))⁻¹ = _
  have hp := (dir_pos n).ne'
  have hd : -(dir n * value m) - l.2 = -dir n * (value m + l.2 / dir n) := by
    field_simp
    ring
  rw [inv_div,hd,show l.1 * (-(dir n * value m)) - dir n*l.2 =
    -dir n * (l.1*value m+l.2) by ring]
  exact mul_div_mul_left _ _ (neg_ne_zero.mpr hp)

theorem tends_to_pole (l : Ln) (m : ℕ) :
    Tendsto (fun n => (forbidden l (wish n m))⁻¹) atTop (𝓝 (pole l m)) := by
  have ht : Tendsto tick atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto dir atTop (𝓝 1) := by
    simpa only [dir,drift,add_zero] using! (tendsto_const_nhds (x := (1:ℝ))).add ht
  simp only [reciprocal]
  have h := ((tendsto_const_nhds (x := value m)).add
    ((tendsto_const_nhds (x := l.2)).div hd one_ne_zero)).div_const (l.1*value m+l.2)
  simpa only [pole,div_one] using! h

theorem eventually_different {u : ℕ → ℝ} (hu : Function.Injective u) (b : ℝ) :
    ∀ᶠ i in atTop, u i ≠ b := by
  by_cases h : ∃ k, u k = b
  · obtain ⟨k,rfl⟩ := h
    exact (eventually_ne_atTop k).mono (fun _ hne he => hne (hu he))
  exact Eventually.of_forall fun k hk => h ⟨k,hk⟩

theorem miss_sequence {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Function.Injective u) (ht : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (hab : a ≠ b) :
    ∀ᶠ i in atTop, ∀ n, u i ≠ v n := by
  obtain ⟨U,V,hU,hV,dis⟩ := t2_separation_nhds hab
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv.eventually hV)
  have hf : ∀ᶠ i in atTop, ∀ n ∈ Iic N, u i ≠ v n :=
    (eventually_all_finite (finite_Iic N)).mpr fun n _ => eventually_different hu (v n)
  filter_upwards [ht.eventually hU,hf] with i hi hs
  intro n
  rcases le_total n N with hn | hn
  · exact hs n hn
  exact fun e => Set.disjoint_left.mp dis hi (e.symm ▸ hN n hn)

def lane (a : ℝ) (i j : ℕ) : ℝ := a + (tick i + tick j)/2
def anchor (a : ℝ) (i : ℕ) : ℝ := a + tick i/2

theorem tick_inj : Function.Injective tick := by
  intro i j h
  exact drift_inj 0 (by simp [drift,h])

theorem lane_inj (a : ℝ) (i : ℕ) : Function.Injective (lane a i) := by
  intro m n h
  unfold lane at h
  exact tick_inj (by linarith only [h])

theorem anchor_inj (a : ℝ) : Function.Injective (anchor a) := by
  intro m n h
  unfold anchor at h
  exact tick_inj (by linarith only [h])

theorem lane_limit (a : ℝ) (i : ℕ) :
    Tendsto (lane a i) atTop (𝓝 (anchor a i)) := by
  have h : Tendsto tick atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [lane,anchor,add_zero] using! (tendsto_const_nhds (x := a)).add
    (((tendsto_const_nhds (x := tick i)).add h).div_const 2)

end Kakeya

#print axioms Kakeya.reciprocal
#print axioms Kakeya.tends_to_pole
#print axioms Kakeya.eventually_different
#print axioms Kakeya.miss_sequence
#print axioms Kakeya.tick_inj
#print axioms Kakeya.lane_inj
#print axioms Kakeya.anchor_inj
#print axioms Kakeya.lane_limit
