import Mathlib

open scoped BigOperators ComplexOrder

def korzekwaThreeDistinguishabilityInRegion (p : Fin 4 → ℝ) : Prop :=
  ((∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1) ∧
    ∃ ρ : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ i, (ρ i).PosSemidef ∧ Matrix.trace (ρ i) = 1) ∧
      (∀ i j, i ≠ j → ρ i * ρ j = 0) ∧
      ∀ i k, (Matrix.diag (ρ i) k).re = p k

noncomputable def korzekwaThreeDistinguishabilityFaceCentre (j k : Fin 4) : ℝ :=
  if k = j then 0 else 1 / 3

noncomputable def korzekwaThreeDistinguishabilityProductVector (a b : ℝ) (k : Fin 4) : ℝ :=
  (a * b) * korzekwaThreeDistinguishabilityFaceCentre 0 k +
    (a * (1 - b)) * korzekwaThreeDistinguishabilityFaceCentre 1 k +
    ((1 - a) * b) * korzekwaThreeDistinguishabilityFaceCentre 2 k +
    ((1 - a) * (1 - b)) * korzekwaThreeDistinguishabilityFaceCentre 3 k

def wishpool_target_prop : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
    korzekwaThreeDistinguishabilityInRegion (korzekwaThreeDistinguishabilityProductVector a b)
