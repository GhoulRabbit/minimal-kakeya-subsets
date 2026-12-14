import KakeyaRays

open Set Filter Topology

noncomputable section
namespace Kakeya

/- A fresh ray finds a gap on a line that must not become complete. -/
theorem fresh (l : Ln) (N : ℕ) {F : Set ℝ} (hf : F.Finite) :
    ∃ s ∈ bank, 1 ≤ |l.1-s| ∧ s ∉ F ∧ ∀ m ≤ N, ∀ n, s ≠ forbidden l (wish n m) := by
  have hb : ∃ a : ℝ, 4 ≤ a ∧ ∀ s ∈ grid a, s ∈ bank ∧ 1 ≤ |l.1-s| := by
    by_cases h : 6 ≤ l.1
    · exact ⟨4, le_rfl, fun s hs =>
        ⟨Or.inl hs,le_trans (by linarith [(grid_bounds hs).2]) (le_abs_self _)⟩⟩
    exact ⟨7,by norm_num, fun s hs =>
      ⟨Or.inr hs,le_trans (by linarith [(grid_bounds hs).1]) (neg_le_abs _)⟩⟩
  obtain ⟨a,ha,good⟩ := hb
  have ai : Function.Injective (fun i => (anchor a i)⁻¹) :=
    fun _ _ e => anchor_inj a (inv_injective e)
  have pick : ∀ᶠ i in atTop, ∀ m ∈ Iic N, (anchor a i)⁻¹ ≠ pole l m :=
    (eventually_all_finite (finite_Iic N)).mpr
      (fun m _ => eventually_different ai (pole l m))
  obtain ⟨i,hi⟩ := pick.exists
  have nz : anchor a i ≠ 0 := by
    unfold anchor tick
    have hv := value_pos i
    have h0 : 0 < a := by linarith
    positivity
  have skip : ∀ᶠ j in atTop, ∀ m ∈ Iic N, ∀ n, (lane a i j)⁻¹ ≠ (forbidden l (wish n m))⁻¹ := by
    apply (eventually_all_finite (finite_Iic N)).mpr
    intro m hm
    exact miss_sequence (fun _ _ e => lane_inj a i (inv_injective e))
      ((lane_limit a i).inv₀ nz) (tends_to_pole l m) (hi m hm)
  have cut : ∀ᶠ j in atTop, ∀ r ∈ F, lane a i j ≠ r :=
    (eventually_all_finite hf).mpr (fun r _ => eventually_different (lane_inj a i) r)
  obtain ⟨j,hj,hcut⟩ := (skip.and cut).exists
  obtain ⟨hs,hd⟩ := good (lane a i j) ⟨(tick i,tick j),⟨tick_mem i,tick_mem j⟩,rfl⟩
  exact ⟨_,hs,hd,fun h => hcut _ h rfl,
    fun m hm n e => hj m hm n (congrArg (fun x : ℝ => x⁻¹) e)⟩

theorem forbidden_eq {l k : Ln} {s x : ℝ} (hne : k ≠ l) (hx : x ≠ 0)
    (h : s*x = l.1*x+l.2) (e : s*x = k.1*x+k.2) : forbidden l k = s := by
  have hu : k.2-l.2 ≠ 0 := by
    intro hd
    have eq := sub_eq_zero.mp hd
    rw [eq] at e
    have em : k.1*x = l.1*x := by linarith only [h,e]
    exact hne (Prod.ext (mul_right_cancel₀ hx em) eq)
  apply (div_eq_iff hu).mpr
  have hb : l.2 = s*x-l.1*x := by linarith only [h]
  have hd : k.2 = s*x-k.1*x := by linarith only [e]
  rw [hb,hd]
  ring

theorem near_wish {l : Ln} {s x : ℝ} (hs : s ∈ bank) (hx : |x| ≤ |l.2|)
    {n m : ℕ} (hon : On (wish n m) (x,s*x)) : (m:ℝ) < 9*|l.2| := by
  change s*x = dir n*x + -(dir n*value m) at hon
  have hp := bank_ok hs
  have hb : |s*x| ≤ 8*|l.2| := by
    rw [abs_mul, abs_of_nonneg (slopes_nonneg hp.1)]
    exact mul_le_mul (slopes_le hp.1) hx (abs_nonneg x) (by norm_num)
  have hv : value m - x ≤ 8*|l.2| := by
    rcases le_total (value m) x with he | he
    · linarith only [he,abs_nonneg l.2]
    have hi := mul_le_mul_of_nonneg_right (dir_ge n) (sub_nonneg.mpr he)
    linarith only [hb,neg_le_abs (s*x),hon,hi]
  unfold value at hv
  linarith only [hv,hx,le_abs_self x]

theorem gap_exists {P : Pattern} (b : Book P) {l : Ln}
    (h0 : l.2 ≠ 0) (hout : l ∉ b.g) (hn : ¬Intended P l) :
    ∃ p, On l p ∧ Spare P p ∧ ∀ k ∈ b.g, ¬On k p := by
  obtain ⟨N,hN⟩ := exists_nat_gt (9*|l.2|)
  obtain ⟨s,hs,hfar,hsafe,hall⟩ := fresh l N (b.gf.image (forbidden l))
  have hd : 1 ≤ |s-l.1| := by rwa [abs_sub_comm]
  have hdn : s-l.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hd)
  let x := l.2 / (s-l.1)
  have hx : x ≠ 0 := div_ne_zero h0 hdn
  have bound : |x| ≤ |l.2| := by
    unfold x
    rw [abs_div]
    exact div_le_self (abs_nonneg _) hd
  have he : s*x = l.1*x+l.2 := by
    have t : x*(s-l.1) = l.2 := div_mul_cancel₀ _ hdn
    linarith only [t]
  have hskip : ∀ k ∈ b.g, k ≠ l → ¬On k (x,s*x) := by
    intro k hk hneq hon
    exact hsafe ⟨k,hk,forbidden_eq hneq hx he hon⟩
  have hpos : s ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (bank_lower hs)).ne'
  refine ⟨(x,s*x),he,⟨Or.inr ⟨s,(bank_ok hs).1,rfl⟩,mul_ne_zero hpos hx,?_⟩,?_⟩
  · rintro k ⟨n,m,hp,rfl⟩ hon
    have hmn : m ≤ N := Nat.le_of_lt
      (by exact_mod_cast (lt_trans (near_wish hs bound hon) hN))
    exact hall m hmn n (forbidden_eq (l := l) (k := wish n m)
      (fun eq => hn ⟨n,m,hp,eq.symm⟩) hx he hon).symm
  · exact fun k hk => hskip k hk (fun e => hout (e ▸ hk))

theorem exclude_line {P : Pattern} (b : Book P) (l : Ln) :
    ∃ t : Book P, b ≤ t ∧ (l.2 ≠ 0 → ¬Intended P l → l ∈ t.g ∨ ∃ p ∈ t.d, On l p) := by
  by_cases h : l.2 ≠ 0 ∧ ¬Intended P l ∧ l ∉ b.g
  · obtain ⟨p,hp,hsp,free⟩ := gap_exists b h.1 h.2.2 h.2.1
    obtain ⟨t,st,hd⟩ := add_gap b p hsp free
    exact ⟨t,st,fun _ _ => Or.inr ⟨p,hd,hp⟩⟩
  refine ⟨b,le_rfl,fun h0 hn => Or.inl ?_⟩
  exact Classical.byContradiction (fun e => h ⟨h0,hn,e⟩)

end Kakeya

#print axioms Kakeya.fresh
#print axioms Kakeya.forbidden_eq
#print axioms Kakeya.near_wish
#print axioms Kakeya.gap_exists
#print axioms Kakeya.exclude_line
