module

public import HodgeAtoms.Nodes.Concepts.RegularSectionVectorBundle
import all HodgeAtoms.Nodes.Concepts.RegularSectionVectorBundle

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

/-- `regularSectionVectorBundle` is the stalkwise condition: wherever the section vanishes in
every residue fiber, some stalk basis makes its coordinates a regular sequence. -/
theorem regularSectionVectorBundle_iff
    {X : Scheme.{u}} (r : ℕ) (E : X.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree X E)
    (hRank : ∀ x : X,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨E, hE⟩ x = r)
    (s : Γ(E, ⊤)) :
    regularSectionVectorBundle r E hE hRank s ↔
      ∀ x : X,
        (∀ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
          ∀ i : Fin r, IsLocalRing.residue (X.presheaf.stalk x)
            (b.repr (E.presheaf.germ ⊤ x (by simp) s) i) = 0) →
        ∃ (b : Module.Basis (Fin r) (X.presheaf.stalk x) (E.presheaf.stalk x)),
          RingTheory.Sequence.IsRegular (X.presheaf.stalk x)
            (List.ofFn fun i : Fin r =>
              b.repr (E.presheaf.germ ⊤ x (by simp) s) i) := by
  unfold regularSectionVectorBundle
  rfl
