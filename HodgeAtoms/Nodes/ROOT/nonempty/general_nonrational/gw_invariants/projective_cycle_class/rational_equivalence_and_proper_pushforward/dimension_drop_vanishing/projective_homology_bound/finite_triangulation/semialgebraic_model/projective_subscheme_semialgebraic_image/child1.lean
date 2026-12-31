module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image.child1.closed_image_homogeneous_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image.child1.finite_homogeneous_generators
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For a closed immersion `j` of a complex scheme into projective `n`-space there are finitely
many homogeneous polynomials whose common zero set, on nonzero vectors, is exactly the set of
complex points in the image of `j`.

The canonical identification sends a nonzero homogeneous coordinate vector `v` to the complex
point `ComplexProjectiveSpace.projectivizationToComplexPoint (Projectivization.mk ℂ v hv)` of
`ℙⁿ_ℂ`. Under that map, `v` lies in the common zero set of the polynomials if and only if the
resulting complex point lies in `Set.range (Point.map j)`, and the image of the common zero set
equals that set of complex points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_semialgebraic_image.child1"]
theorem projective_subscheme_finite_homogeneous_zero_locus (n : Nat)
    (X : Over (Spec (CommRingCat.of ℂ)))
    (j : X ⟶ Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ))))
    [IsClosedImmersion j.left] :
    ∃ s : Finset (MvPolynomial (Fin (n + 1)) ℂ),
      (∀ f ∈ s, ∃ d : Nat, MvPolynomial.IsHomogeneous f d) ∧
      (Set.image
          (fun v : {v : ComplexProjectiveSpace.CoordinateSpace n // v ≠ 0} =>
            ComplexProjectiveSpace.projectivizationToComplexPoint
              (Projectivization.mk ℂ v.1 v.2))
          {v | ∀ f ∈ s, MvPolynomial.eval v.1 f = 0}) =
        Set.range (Point.map j) ∧
      ∀ (v : ComplexProjectiveSpace.CoordinateSpace n) (hv : v ≠ 0),
        (∀ f ∈ s, MvPolynomial.eval v f = 0) ↔
          ComplexProjectiveSpace.projectivizationToComplexPoint
              (Projectivization.mk ℂ v hv) ∈
            Set.range (Point.map j) := by
  classical
  obtain ⟨I, hIhom, hI⟩ :=
    projectiveSubschemeClosedImageHomogeneousIdeal (n := n) X j
  obtain ⟨s, hspan, hshom⟩ :=
    projectiveSubschemeFiniteHomogeneousGenerators (σ := Fin (n + 1)) I hIhom
  -- a vector kills every element of `I` iff it kills every element of `s`
  have hzero : ∀ (v : ComplexProjectiveSpace.CoordinateSpace n),
      (∀ f ∈ I, MvPolynomial.eval v f = 0) ↔ (∀ f ∈ s, MvPolynomial.eval v f = 0) := by
    intro v
    constructor
    · intro h f hf
      exact h f (hspan ▸ Ideal.subset_span hf)
    · intro h f hf
      rw [← hspan] at hf
      have := Submodule.span_induction (p := fun g _ => MvPolynomial.eval v g = 0)
        (fun g hg => h g hg) (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun a g _ hag => by simp [hag]) hf
      exact this
  refine ⟨s, hshom, ?_, ?_⟩
  · show Set.image
        (fun v : {v : ComplexProjectiveSpace.CoordinateSpace n // v ≠ 0} =>
          ComplexProjectiveSpace.projectivizationToComplexPoint (Projectivization.mk ℂ v.1 v.2))
        {v | ∀ f ∈ s, MvPolynomial.eval v.1 f = 0} =
        Set.range (Point.map j : ComplexPoint X → ComplexPoint
          (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))))
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨v, hv⟩, hvs, rfl⟩
      simpa only [ComplexProjectiveSpace.projectivizationToComplexPoint_mk] using
        (hI v hv).mp ((hzero v).mpr hvs)
    · intro w hw
      obtain ⟨u, hu⟩ := ComplexProjectiveSpace.surjective_projectivizationToComplexPoint
        (n := n) w
      refine ⟨⟨u.rep, u.rep_ne_zero⟩, ?_, ?_⟩
      · show ∀ f ∈ s, MvPolynomial.eval u.rep f = 0
        apply (hzero u.rep).mp
        apply (hI u.rep u.rep_ne_zero).mpr
        rw [← ComplexProjectiveSpace.projectivizationToComplexPoint_mk,
          Projectivization.mk_rep]
        exact hu.symm ▸ hw
      · show ComplexProjectiveSpace.projectivizationToComplexPoint
          (Projectivization.mk ℂ u.rep u.rep_ne_zero) = w
        rw [Projectivization.mk_rep]; exact hu
  · intro v hv
    rw [← hzero v]
    simpa only [ComplexProjectiveSpace.projectivizationToComplexPoint_mk] using hI v hv

end HodgeAtoms
