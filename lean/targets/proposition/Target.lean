import Mathlib

private def copies {v : ℕ} (c : ℕ) (G : SimpleGraph (Fin v)) :
    SimpleGraph (Fin c × Fin v) :=
  SimpleGraph.fromRel (fun u w ↦ u.1 = w.1 ∧ G.Adj u.2 w.2)

private def arrows {v a b : Type} (F : SimpleGraph v)
    (A : SimpleGraph a) (B : SimpleGraph b) : Prop :=
  ∀ R : SimpleGraph v, R ≤ F → A.IsContained R ∨ B.IsContained (F \ R)

private noncomputable def vertexRamsey {a b : Type}
    (A : SimpleGraph a) (B : SimpleGraph b) : ℕ :=
  sInf {N : ℕ | arrows (⊤ : SimpleGraph (Fin N)) A B}

def wishpool_target_prop : Prop :=
  ∀ (g h : ℕ) (G : SimpleGraph (Fin g)) (H : SimpleGraph (Fin h))
    (m n f : ℕ) (F : SimpleGraph (Fin f)),
    0 < g → 0 < m → 0 < n → arrows F (copies m G) (copies n H) →
      (copies (vertexRamsey (copies m G) (copies n H) / g) G).IsContained F
