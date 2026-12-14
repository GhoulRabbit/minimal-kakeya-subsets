import KakeyaRecognition

open Set Filter Topology

noncomputable section
namespace Kakeya

/- The quantifiers here are over every real slope, intercept and abscissa.
   No measurability is imposed on a subset of the ambient plane. -/
def HasLines (A : Set Pt) : Prop :=
  ∀ a : ℝ, ∃ b : ℝ, ∀ x : ℝ, (x,a*x+b) ∈ A

def Hits (P : Pattern) (D : Set ℕ) : Prop :=
  ∀ n, ∃ m, P n m ∧ m ∈ D

theorem hasLines_iff (A : Set Pt) : HasLines A ↔ ∀ a : ℝ, ∃ b : ℝ, Whole A (a,b) := by
  constructor
  · intro h a
    obtain ⟨b,hb⟩ := h a
    refine ⟨b,?_⟩
    rintro ⟨x,y⟩ he
    change y = a*x+b at he
    rw [he]
    exact hb x
  · intro h a
    obtain ⟨b,hb⟩ := h a
    exact ⟨b,fun x => hb _ rfl⟩

theorem Whole.up {A B : Set Pt} {l : Ln} (h : Whole A l) (sub : A ⊆ B) :
    Whole B l := fun p hp => sub (h p hp)

variable {P : Pattern} {G : Set Ln} {D : Set ℕ} {B : Set Pt}

theorem required_slope (hd : Done P G) {n : ℕ} {l : Ln} (h : Whole (plane G D) l)
    (e : l.1 = dir n) : ∃ m, P n m ∧ l = wish n m ∧ m ∈ D := by
  rcases (classify hd).mp h with h0|hg|⟨i,m,hp,rfl,hm⟩
  · exact (h0.2 (by rw [e]; exact dir_slope n)).elim
  · exact ((hd.ok l hg).2.1 ⟨n,e.symm⟩).elim
  · have he : i = n := drift_inj 1 e
    subst n
    exact ⟨m,hp,rfl,hm⟩

theorem other_unique (hd : Done P G) {l k : Ln} (hl : Whole (plane G D) l)
    (hk : Whole (plane G D) k) (ha : l.1 ∉ specials) (e : l.1 = k.1) : l = k := by
  have test (j : Ln) (hj : Whole (plane G D) j) (he : j.1 = l.1) :
      (j.2 = 0 ∧ l.1 ∉ slopes) ∨ j ∈ G := by
    rcases (classify hd).mp hj with hr|hg|⟨n,m,_,rfl,_⟩
    · exact Or.inl ⟨hr.1, fun h => hr.2 (he.symm ▸ h)⟩
    · exact Or.inr hg
    · exact (ha ⟨n,he⟩).elim
  rcases test l hl rfl with rl|gl <;> rcases test k hk e.symm with rk|gk
  · exact Prod.ext e (rl.1.trans rk.1.symm)
  · exact (rl.2 (e.symm ▸ (hd.ok k gk).1)).elim
  · exact (rk.2 (hd.ok l gl).1).elim
  · exact hd.once l gl k gk e

theorem ordinary_line (hd : Done P G) {a : ℝ} (h : a ∉ specials) :
    ∃ b : ℝ, Whole (base G) (a,b) := by
  by_cases ha : a ∈ slopes
  · obtain ⟨⟨f,b⟩,hg,rfl⟩ := hd.fill a ha h
    exact ⟨b,fun _ e => Or.inr (Or.inr ⟨(f,b),hg,e⟩)⟩
  · exact ⟨0,good_ray ha⟩

theorem line_test (hd : Done P G) : HasLines (plane G D) ↔ Hits P D := by
  rw [hasLines_iff]
  constructor
  · intro h n
    obtain ⟨b,hb⟩ := h (dir n)
    obtain ⟨m,h2,_,h3⟩ := required_slope hd hb rfl
    exact ⟨m,h2,h3⟩
  · intro h a
    by_cases hx : a ∈ specials
    · obtain ⟨n,rfl⟩ := hx
      obtain ⟨m,h2,h3⟩ := h n
      exact ⟨_,complete_wish hd h2 h3⟩
    obtain ⟨b,hb⟩ := ordinary_line hd hx
    exact ⟨b,hb.up subset_union_left⟩

theorem keep_line (hd : Done P G) (inside : B ⊆ plane G D) (rich : HasLines B)
    {l : Ln} (hl : Whole (base G) l) (ha : l.1 ∉ specials) : Whole B l := by
  obtain ⟨b,hb⟩ := (hasLines_iff _).mp rich l.1
  have eq := other_unique hd (hl.up (show base G ⊆ plane G D from subset_union_left))
    (hb.up inside) ha rfl
  exact eq.symm ▸ hb

theorem forced (hd : Done P G) (inside : B ⊆ plane G D) (rich : HasLines B) :
    base G ⊆ B := by
  rintro p (hw|ho|⟨l,hl,hp⟩)
  · have hx : p.1 ≠ 0 := fun h => hw (Or.inl h)
    have e : p.2 = (p.2 / p.1)*p.1 := (div_mul_cancel₀ p.2 hx).symm
    have hs : p.2/p.1 ∉ slopes := fun h => hw (Or.inr ⟨_,h,e⟩)
    have hns : p.2/p.1 ∉ specials := by
      rintro ⟨n,hn⟩
      exact hs (hn ▸ dir_slope n)
    apply keep_line hd inside rich (good_ray hs) hns p
    exact (show p.2 = p.2 / p.1 * p.1 + 0 by rwa [add_zero])
  · have hs : (-1:ℝ) ∉ slopes := fun h => by linarith [slopes_nonneg h]
    have hns : (-1:ℝ) ∉ specials := by
      rintro ⟨n,h⟩
      linarith [dir_pos n]
    rw [ho]
    apply keep_line hd inside rich (good_ray hs) hns
    change (0:ℝ) = -1*0+0
    ring
  · have hg : Whole (base G) l := fun _ e => Or.inr (Or.inr ⟨l,hl,e⟩)
    exact keep_line hd inside rich hg (hd.ok l hl).2.1 p hp

theorem plane_order (hd : Done P G) {E : Set ℕ} :
    plane G D ⊆ plane G E ↔ D ⊆ E := by
  constructor
  · exact fun h _ hm => (mem_mark hd).mp (h ((mem_mark hd).mpr hm))
  · exact fun h => union_subset_union_right _ (image_subset _ h)

theorem precise (hd : Done P G) : (B ⊆ plane G D ∧ HasLines B) ↔
    ∃ E, E ⊆ D ∧ Hits P E ∧ B = plane G E := by
  constructor
  · rintro ⟨sub,rich⟩
    let E := mark ⁻¹' B
    have he : E ⊆ D := fun _ h => (mem_mark hd).mp (sub h)
    have eq : B = plane G E := by
      apply Subset.antisymm
      · intro p hp
        rcases sub hp with h|⟨i,_,rfl⟩
        · exact Or.inl h
        exact Or.inr ⟨i,hp,rfl⟩
      · rintro p (h | ⟨i,h,rfl⟩)
        · exact forced hd sub rich h
        exact h
    exact ⟨E,he,(line_test hd).mp (eq ▸ rich),eq⟩
  · rintro ⟨E,he,hit,rfl⟩
    exact ⟨(plane_order hd).mpr he,(line_test hd).mpr hit⟩

end Kakeya

#print axioms Kakeya.hasLines_iff
#print axioms Kakeya.Whole.up
#print axioms Kakeya.required_slope
#print axioms Kakeya.other_unique
#print axioms Kakeya.ordinary_line
#print axioms Kakeya.line_test
#print axioms Kakeya.keep_line
#print axioms Kakeya.forced
#print axioms Kakeya.plane_order
#print axioms Kakeya.precise
