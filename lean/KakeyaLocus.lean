import KakeyaCoordinates

open Set Filter Topology

noncomputable section
namespace Kakeya

/- The exceptional rays have a common countable closed enclosure for
   *all* possible auxiliary intersections, before any choices are made. -/
def On (l : Ln) (p : Pt) : Prop := p.2 = l.1 * p.1 + l.2
def Whole (A : Set Pt) (l : Ln) : Prop := ∀ p : Pt, On l p → p ∈ A
def wall : Set Pt := {p | p.1 = 0 ∨ ∃ s ∈ slopes, p.2 = s * p.1}
def traceSet : Set Pt :=
  {p | ∃ f ∈ slopes, ∃ u ∈ coords, u * (p.2 - f*p.1) = 1}

def cage : Set Pt := insert ((0,0) : Pt) (wall ∩ traceSet)
def ray (s : ℝ) : Ln := (s,0)
def wish (n m : ℕ) : Ln := (dir n, -(dir n * value m))

theorem wall_closed : IsClosed wall := by
  let : CompactSpace (↥slopes) := isCompact_iff_compactSpace.mp slopes_compact
  let E : Set (Pt × (↥slopes)) := {z | z.1.2 = z.2.val * z.1.1}
  have hE : IsClosed E := isClosed_eq (by fun_prop) (by fun_prop)
  have h : wall = {p : Pt | p.1 = 0} ∪ (Prod.fst '' E) := by
    ext p
    constructor
    · rintro (hp | ⟨s,hs,hp⟩)
      · exact Or.inl hp
      exact Or.inr ⟨(p,⟨s,hs⟩),hp,rfl⟩
    · rintro (hp | ⟨⟨q,s⟩,hq,rfl⟩)
      · exact Or.inl hp
      exact Or.inr ⟨s.val,s.property,hq⟩
  rw [h]
  exact (isClosed_eq continuous_fst continuous_const).union
    (isClosedMap_fst_of_compactSpace E hE)

theorem trace_closed : IsClosed traceSet := by
  let : CompactSpace (↥slopes) := isCompact_iff_compactSpace.mp slopes_compact
  let : CompactSpace (↥coords) := isCompact_iff_compactSpace.mp coords_compact
  let E : Set (Pt × ((↥slopes) × (↥coords))) :=
    {z | z.2.2.val * (z.1.2 - z.2.1.val*z.1.1) = 1}
  have hE : IsClosed E := isClosed_eq (by fun_prop) continuous_const
  have h : traceSet = Prod.fst '' E := by
    ext p
    constructor
    · rintro ⟨f,hf,u,hu,hp⟩
      exact ⟨(p, ⟨f,hf⟩,⟨u,hu⟩),hp,rfl⟩
    · rintro ⟨⟨q,f,u⟩,hq,rfl⟩
      exact ⟨f.val,f.property,u.val,u.property,hq⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace E hE

theorem cage_closed : IsClosed cage :=
  isClosed_singleton.union (wall_closed.inter trace_closed)

theorem cage_countable : cage.Countable := by
  let cut : (ℝ × (ℝ × ℝ)) → Pt :=
    fun z => let x := (1/z.2.2)/(z.1-z.2.1)
             (x, z.2.1*x + 1/z.2.2)
  apply Set.Countable.insert
  apply ((slopes_countable.prod (slopes_countable.prod coords_countable)).image cut).mono
  rintro ⟨x,y⟩ ⟨hw, f,hf,u,hu,e⟩
  change u * (y - f*x) = 1 at e
  have huv : u ≠ 0 := by intro h; rw [h,zero_mul] at e; exact zero_ne_one e
  have hy : y - f*x = 1/u := (eq_div_iff huv).mpr (by rwa [mul_comm])
  have yh : y = f*x + 1/u := by linarith only [hy]
  rcases hw with hx | ⟨s,hs,hx⟩
  · change x = 0 at hx
    refine ⟨(f,f,u), ⟨hf,hf,hu⟩, ?_⟩
    apply Prod.ext
    · simp [cut,hx]
    · simp [cut,yh,hx]
  · change y = s*x at hx
    have hsf : s-f ≠ 0 := by
      intro h
      rw [hx, sub_eq_zero.mp h, sub_self, mul_zero] at e
      exact zero_ne_one e
    have xp : (1/u)/(s-f) = x := (div_eq_iff hsf).mpr (by linarith only [hx,hy])
    refine ⟨(s,f,u), ⟨hs,hf,hu⟩, ?_⟩
    change ((1/u)/(s-f),f*((1/u)/(s-f)) + 1/u) = (x,y)
    rw [xp,← yh]

theorem wall_yaxis (b : ℝ) : ((0,b) : Pt) ∈ wall := Or.inl rfl
theorem wall_xaxis (x : ℝ) : ((x,0) : Pt) ∈ wall :=
  Or.inr ⟨0, Or.inl rfl, (zero_mul x).symm⟩

theorem of_support {l : Ln} (hf : l.1 ∈ slopes) (hb : l.2 ≠ 0)
    (hu : 1/l.2 ∈ coords) {p : Pt} (hp : p ∈ wall) (hl : On l p) : p ∈ cage := by
  refine Or.inr ⟨hp,l.1,hf,1/l.2,hu,?_⟩
  unfold On at hl
  rw [hl,add_sub_cancel_left]
  field_simp

theorem wish_caged {n m : ℕ} {p : Pt} (hw : p ∈ wall) (hp : On (wish n m) p) :
    p ∈ cage :=
  of_support (l := wish n m) (dir_slope n)
    (neg_ne_zero.mpr (mul_pos (dir_pos n) (value_pos m)).ne') (vert_mem m n) hw hp

theorem mark_on (n m : ℕ) : On (wish n m) (mark m) := by
  change 0 = dir n*value m + -(dir n*value m)
  ring

theorem mark_caged (m : ℕ) : mark m ∈ cage :=
  wish_caged (wall_xaxis _) (mark_on 0 m)

theorem count_compl {s : Set Pt} (hs : s.Countable) : IsGδ sᶜ := by
  let := hs.to_subtype
  have he : sᶜ = ⋂ p : ↥s, ({p.val} : Set Pt)ᶜ := by
    ext p
    rw [mem_iInter]
    exact ⟨fun h q e => h ((show p = q.val from e).symm ▸ q.property),
        fun h hp => h ⟨p,hp⟩ rfl⟩
  rw [he]
  exact IsGδ.iInter (fun _ => isClosed_singleton.isOpen_compl.isGδ)

theorem points_regular {A : Set Pt} (base : wallᶜ ⊆ A) (inside : A ∩ wall ⊆ cage) :
    IsGδ A ∧ IsGδ Aᶜ ∧ MeasurableSet A := by
  have ha : IsGδ A := by
    have eq : A = wallᶜ ∪ (cage ∩ (cage \ A)ᶜ) := by
      ext x
      simp only [mem_union,mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
      constructor
      · intro h
        by_cases hx : x ∈ wall
        · exact Or.inr ⟨inside ⟨h,hx⟩, fun v => v.2 h⟩
        exact Or.inl hx
      · rintro (hw | ⟨hx,h⟩)
        · exact base hw
        exact Classical.byContradiction fun h' => h ⟨hx,h'⟩
    rw [eq]
    exact wall_closed.isOpen_compl.isGδ.union
      (cage_closed.isGδ.inter (count_compl (cage_countable.mono Set.sdiff_subset)))
  refine ⟨ha, ?_, ha.measurableSet⟩
  have eq : Aᶜ = wall ∩ (A ∩ wall)ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff]
    constructor
    · exact fun h => ⟨Classical.byContradiction fun w => h (base w), fun z => h z.1⟩
    · exact fun h e => h.2 ⟨e,h.1⟩
  rw [eq]
  exact wall_closed.isGδ.inter (count_compl (cage_countable.mono inside))

def suspects : Set Ln :=
  (fun z : Pt × Pt => (-z.1.2 / z.2.1, z.1.2)) '' (cage ×ˢ cage)

theorem suspects_countable : suspects.Countable :=
  (cage_countable.prod cage_countable).image _

theorem full_suspect {A : Set Pt} (inside : A ∩ wall ⊆ cage)
    {l : Ln} (h : Whole A l) (hb : l.2 ≠ 0) : l ∈ suspects := by
  rcases l with ⟨a,b⟩
  change b ≠ 0 at hb
  have hv : (0,b) ∈ cage :=
    inside ⟨h _ (show b = a*0+b by ring), wall_yaxis b⟩
  by_cases ha : a = 0
  · exact ⟨((0,b),(0,b)),⟨hv,hv⟩, by simp [ha]⟩
  have hh : (-b/a,0) ∈ cage := by
    refine inside ⟨h (-b/a,0) ?_, wall_xaxis _⟩
    change 0 = a*(-b/a)+b
    field_simp
    ring
  refine ⟨((0,b),(-b/a,0)),⟨hv,hh⟩, ?_⟩
  change (-b / (-b/a), b) = (a,b)
  have eq : -b / (-b/a) = a := by field_simp
  rw [eq]

end Kakeya

#print axioms Kakeya.wall_closed
#print axioms Kakeya.trace_closed
#print axioms Kakeya.cage_closed
#print axioms Kakeya.cage_countable
#print axioms Kakeya.wall_yaxis
#print axioms Kakeya.wall_xaxis
#print axioms Kakeya.of_support
#print axioms Kakeya.wish_caged
#print axioms Kakeya.mark_on
#print axioms Kakeya.mark_caged
#print axioms Kakeya.count_compl
#print axioms Kakeya.points_regular
#print axioms Kakeya.suspects_countable
#print axioms Kakeya.full_suspect
