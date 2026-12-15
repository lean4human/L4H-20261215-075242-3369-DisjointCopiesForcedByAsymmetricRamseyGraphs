import Target

def e3369C {v : ℕ} (c : ℕ) (G : SimpleGraph (Fin v)) : SimpleGraph (Fin c × Fin v) :=
  SimpleGraph.fromRel (fun u w ↦ u.1 = w.1 ∧ G.Adj u.2 w.2)

def e3369A {v a b : Type} (F : SimpleGraph v) (A : SimpleGraph a) (B : SimpleGraph b) : Prop :=
  ∀ R : SimpleGraph v, R ≤ F → A.IsContained R ∨ B.IsContained (F \ R)

noncomputable def e3369R {a b : Type} (A : SimpleGraph a) (B : SimpleGraph b) : ℕ :=
  sInf {N : ℕ | e3369A (⊤ : SimpleGraph (Fin N)) A B}

def e3369S : SimpleGraph (Fin 4) := SimpleGraph.fromRel (fun i _ => i = 0)

theorem e3369S_adj (a b : Fin 4) : e3369S.Adj a b ↔ a ≠ b ∧ (a = 0 ∨ b = 0) := by
  unfold e3369S
  rw [SimpleGraph.fromRel_adj]

theorem e3369C_adj {v c : ℕ} (G : SimpleGraph (Fin v)) (u w : Fin c × Fin v)
    (h : (e3369C c G).Adj u w) : u.1 = w.1 ∧ G.Adj u.2 w.2 := by
  unfold e3369C at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩
  · exact h
  · exact ⟨h.1.symm, h.2.symm⟩

theorem e3369_arrows (F : SimpleGraph (Fin 4)) (hF : e3369S ≤ F) :
    e3369A F (e3369C 1 (⊤ : SimpleGraph (Fin 2))) (e3369C 1 e3369S) := by
  intro R _
  by_cases hedge : ∃ a b, R.Adj a b
  · left
    obtain ⟨a, b, hab⟩ := hedge
    refine ⟨⟨⟨fun u => ![a, b] u.2, ?_⟩, ?_⟩⟩
    · intro u w huw
      obtain ⟨-, h2⟩ := e3369C_adj _ u w huw
      rw [SimpleGraph.top_adj] at h2
      rcases u with ⟨u1, u2⟩
      rcases w with ⟨w1, w2⟩
      fin_cases u2 <;> fin_cases w2
      · exact absurd rfl h2
      · exact hab
      · exact hab.symm
      · exact absurd rfl h2
    · intro u w huw
      rcases u with ⟨u1, u2⟩
      rcases w with ⟨w1, w2⟩
      have h1 : u1 = w1 := Subsingleton.elim _ _
      subst h1
      fin_cases u2 <;> fin_cases w2
      · rfl
      · exact (hab.ne huw).elim
      · exact (hab.ne huw.symm).elim
      · rfl
  · right
    refine ⟨⟨⟨fun u => u.2, ?_⟩, ?_⟩⟩
    · intro u w huw
      obtain ⟨-, h2⟩ := e3369C_adj _ u w huw
      exact (SimpleGraph.sdiff_adj F R _ _).mpr ⟨hF h2, fun h => hedge ⟨_, _, h⟩⟩
    · intro u w huw
      exact Prod.ext (Subsingleton.elim _ _) huw

theorem e3369_vR : e3369R (e3369C 1 (⊤ : SimpleGraph (Fin 2))) (e3369C 1 e3369S) = 4 := by
  have h4 : (4 : ℕ) ∈ {N : ℕ | e3369A (⊤ : SimpleGraph (Fin N))
      (e3369C 1 (⊤ : SimpleGraph (Fin 2))) (e3369C 1 e3369S)} := e3369_arrows ⊤ le_top
  apply le_antisymm (Nat.sInf_le h4)
  apply le_csInf ⟨4, h4⟩
  intro N hN
  rcases hN ⊥ bot_le with hc | hc
  · obtain ⟨c⟩ := hc
    have hadj : (e3369C 1 (⊤ : SimpleGraph (Fin 2))).Adj (0, 0) (0, 1) := by
      unfold e3369C
      rw [SimpleGraph.fromRel_adj]
      exact ⟨by decide, Or.inl ⟨rfl, by simp⟩⟩
    exact absurd (c.toHom.map_adj hadj) (by simp)
  · obtain ⟨c⟩ := hc
    have := Fintype.card_le_of_injective c.toHom c.injective'
    simpa using this

theorem e3369_no : ¬ (e3369C 2 (⊤ : SimpleGraph (Fin 2))).IsContained e3369S := by
  rintro ⟨c⟩
  have hadj : ∀ i : Fin 2, (e3369C 2 (⊤ : SimpleGraph (Fin 2))).Adj (i, 0) (i, 1) := by
    intro i
    unfold e3369C
    rw [SimpleGraph.fromRel_adj]
    exact ⟨by simp, Or.inl ⟨rfl, by simp⟩⟩
  have h0 := ((e3369S_adj _ _).mp (c.toHom.map_adj (hadj 0))).2
  have h1 := ((e3369S_adj _ _).mp (c.toHom.map_adj (hadj 1))).2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    exact absurd (c.injective' (h0.trans h1.symm)) (by decide)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h' : ∀ (g h : ℕ) (G : SimpleGraph (Fin g)) (H : SimpleGraph (Fin h))
      (m n f : ℕ) (F : SimpleGraph (Fin f)),
      0 < g → 0 < m → 0 < n → e3369A F (e3369C m G) (e3369C n H) →
        (e3369C (e3369R (e3369C m G) (e3369C n H) / g) G).IsContained F := h
  have hc := h' 2 4 ⊤ e3369S 1 1 4 e3369S (by norm_num) one_pos one_pos
    (e3369_arrows _ le_rfl)
  rw [e3369_vR] at hc
  exact e3369_no hc
