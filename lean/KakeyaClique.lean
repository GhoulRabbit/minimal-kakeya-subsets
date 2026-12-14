import KakeyaMinimal

open Set Filter Topology

noncomputable section
namespace Kakeya

/- One fixed hypergraph. A graph is the *set of allowed pair tokens*.
   The incidence matrix of the hypergraph never changes. -/
def vertex (i : ℕ) := 3*i+1
def aux (i : ℕ) := 3*i
def token (i j : ℕ) := 3*Nat.pairEquiv (i,j)+2

theorem token_inj {i j k m : ℕ} (h : token i j = token k m) : i = k ∧ j = m := by
  unfold token at h
  have he : Nat.pairEquiv (i,j) = Nat.pairEquiv (k,m) := by omega
  exact Prod.mk.inj (Nat.pairEquiv.injective he)

theorem vx_ne (i j : ℕ) : vertex i ≠ aux j := by unfold vertex aux; omega
theorem tk_ne (i j k : ℕ) : token i j ≠ vertex k ∧ token i j ≠ aux k := by
  unfold token vertex aux
  omega

abbrev Clause := (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ℕ)

def rule : Clause → ℕ → Prop
  | .inl (i,j), x => ¬ i < j ∨ x = vertex i ∨ x = vertex j ∨ x = token i j
  | .inr (.inl (i,j)), x => j < i ∨ x = aux i ∨ x = vertex j
  | .inr (.inr n), x => ∃ i ≥ n, x = aux i

def incidence : Pattern := fun n => rule ((Denumerable.eqv Clause).symm n)

def Clique (E : Pattern) (J : Set ℕ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i < j → E i j

def chosen (D : Set ℕ) := {i | vertex i ∉ D}

def Valid (D : Set ℕ) : Prop :=
  (∀ i j, i < j → vertex i ∈ D ∨ vertex j ∈ D ∨ token i j ∈ D) ∧
  (∀ i j, i ≤ j → aux i ∈ D ∨ vertex j ∈ D) ∧
  (∀ n, ∃ i ≥ n, aux i ∈ D)

theorem rules_iff (D : Set ℕ) : Hits incidence D ↔ Valid D := by
  constructor
  · intro h
    have all (q : Clause) : ∃ x, rule q x ∧ x ∈ D := by
      simpa only [incidence,Equiv.symm_apply_apply] using h (Denumerable.eqv Clause q)
    refine ⟨?_,?_,?_⟩
    · intro i j lt
      obtain ⟨x,hx,hD⟩ := all (.inl (i,j))
      rcases hx with bad | rfl | rfl | rfl
      · exact (bad lt).elim
      · exact Or.inl hD
      · exact Or.inr (Or.inl hD)
      exact Or.inr (Or.inr hD)
    · intro i j le
      obtain ⟨x,hx,hD⟩ := all (.inr (.inl (i,j)))
      rcases hx with bad | rfl | rfl
      · exact (not_lt.mpr le bad).elim
      · exact Or.inl hD
      exact Or.inr hD
    · intro n
      obtain ⟨x,⟨i,hi,rfl⟩,hD⟩ := all (.inr (.inr n))
      exact ⟨i,hi,hD⟩
  · rintro ⟨hc,hp,ht⟩ n
    change ∃ x, rule ((Denumerable.eqv Clause).symm n) x ∧ x ∈ D
    obtain ⟨r,_,hr⟩ := ht 0
    rcases (Denumerable.eqv Clause).symm n with ⟨i,j⟩ | ⟨i,j⟩ | k
    · by_cases hij : i < j
      · rcases hc i j hij with hi | hj | he
        · exact ⟨_,Or.inr (Or.inl rfl),hi⟩
        · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),hj⟩
        exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),he⟩
      exact ⟨_,Or.inl hij,hr⟩
    · rcases lt_or_ge j i with hj | hj
      · exact ⟨_,Or.inl hj,hr⟩
      rcases hp i j hj with ha | hv
      · exact ⟨_,Or.inr (Or.inl rfl),ha⟩
      exact ⟨_,Or.inr (Or.inr rfl),hv⟩
    · obtain ⟨i,hi,hd⟩ := ht k
      exact ⟨_,⟨i,hi,rfl⟩,hd⟩

def exactChoice (J : Set ℕ) : Set ℕ :=
  {x | (∃ i, x = aux i) ∨ (∃ i, i ∉ J ∧ x = vertex i) ∨
       ∃ i ∈ J, ∃ j ∈ J, i < j ∧ x = token i j}

def available (E : Pattern) : Set ℕ :=
  {x | (∃ i, x = aux i) ∨ (∃ i, x = vertex i) ∨
       ∃ i j, i < j ∧ E i j ∧ x = token i j}

theorem recover_vertex (J : Set ℕ) (i : ℕ) : vertex i ∈ exactChoice J ↔ i ∉ J := by
  constructor
  · rintro (⟨k,h⟩|⟨k,hk,he⟩|⟨k,_,l,_,_,he⟩)
    · exact (vx_ne _ _ h).elim
    · have e : i = k := by unfold vertex at he; omega
      exact e.symm ▸ hk
    exact ((tk_ne k l i).1 he.symm).elim
  exact fun hi => Or.inr (Or.inl ⟨i,hi,rfl⟩)

theorem recover_token {J : Set ℕ} {i j} (h : token i j ∈ exactChoice J) :
    i ∈ J ∧ j ∈ J ∧ i < j := by
  rcases h with ⟨k,hk⟩|⟨k,_,hk⟩|⟨k,hk,l,hl,hlt,he⟩
  · exact ((tk_ne i j k).2 hk).elim
  · exact ((tk_ne i j k).1 hk).elim
  obtain ⟨rfl,rfl⟩ := token_inj he
  exact ⟨hk,hl,hlt⟩

theorem recover_edge {E : Pattern} {i j} (h : token i j ∈ available E) :
    i < j ∧ E i j := by
  rcases h with ⟨k,hk⟩|⟨k,hk⟩|⟨k,l,hlt,he,eq⟩
  · exact ((tk_ne i j k).2 hk).elim
  · exact ((tk_ne i j k).1 hk).elim
  obtain ⟨rfl,rfl⟩ := token_inj eq
  exact ⟨hlt,he⟩

theorem ambient_valid (E : Pattern) : Hits incidence (available E) := by
  have a (i : ℕ) : aux i ∈ available E := Or.inl ⟨i,rfl⟩
  have v (i : ℕ) : vertex i ∈ available E := Or.inr (Or.inl ⟨i,rfl⟩)
  exact (rules_iff _).mpr ⟨fun i _ _ => Or.inl (v i),fun i _ _ => Or.inl (a i),
      fun n => ⟨n,le_rfl,a n⟩⟩

theorem fits {J : Set ℕ} {E : Pattern} :
    exactChoice J ⊆ available E ↔ Clique E J := by
  constructor
  · intro h i hi j hj hij
    exact (recover_edge (h (show token i j ∈ exactChoice J from
      Or.inr (Or.inr ⟨i,hi,j,hj,hij,rfl⟩)))).2
  · rintro h x (a|⟨i,_,rfl⟩|⟨i,hi,j,hj,hlt,rfl⟩)
    · exact Or.inl a
    · exact Or.inr (Or.inl ⟨i,rfl⟩)
    exact Or.inr (Or.inr ⟨i,j,hlt,h i hi j hj hlt,rfl⟩)

end Kakeya

#print axioms Kakeya.token_inj
#print axioms Kakeya.vx_ne
#print axioms Kakeya.tk_ne
#print axioms Kakeya.rules_iff
#print axioms Kakeya.recover_vertex
#print axioms Kakeya.recover_token
#print axioms Kakeya.recover_edge
#print axioms Kakeya.ambient_valid
#print axioms Kakeya.fits
