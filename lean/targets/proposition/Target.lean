import Mathlib

open Function Set
open scoped Topology Uniformity SetRel

private abbrev FiniteMonoidCALattice (D : ℕ) := Fin D → ℤ

private def finiteMonoidCASensitive {X : Type*} [UniformSpace X] (F : X → X) : Prop :=
  ∃ U ∈ 𝓤 X, ∀ x, ∀ V ∈ 𝓤 X, ∃ y k, (x, y) ∈ V ∧ (F^[k] x, F^[k] y) ∉ U

/-- The finite-monoid extension of Theorem 6 asked in §9 of arXiv:2611.16746v1. -/
def wishpool_target_prop : Prop :=
  ∀ (D : ℕ), 2 ≤ D → ∀ (A : Type) [Fintype A] [Monoid A],
    letI : UniformSpace A := ⊥
    let X := FiniteMonoidCALattice D → A
    ∀ F : X →* X,
      (∃ (W : Finset (FiniteMonoidCALattice D)) (rule : (W → A) → A),
        (F : X → X) = fun x z => rule (fun w => x (z + w.val))) →
      Continuous (F : X → X) →
      (∀ (u : FiniteMonoidCALattice D) (x : X),
        F (fun z => x (u + z)) = fun z => F x (u + z)) →
      (UniformEquicontinuous (fun k : ℕ => (F : X → X)^[k]) ∧
        Dynamics.coverEntropy F univ = 0) ∨
      (finiteMonoidCASensitive F ∧ Dynamics.coverEntropy F univ = ⊤)
