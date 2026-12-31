module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

/-- The prescribed projective zero locus of a smooth cubic, with its quotient-induced analytic
topology, is homeomorphic to the algebraic complex-point space of the native cubic scheme; that
scheme morphism is smooth of relative dimension four. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points.child1"]
theorem cubicFourfoldComplexPointsAnalyticBridge
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    let X : Type :=
      {p : Projectivization ℂ (Fin 6 → ℂ) //
        ∀ v : Fin 6 → ℂ, ∀ hv : v ≠ 0, Projectivization.mk ℂ v hv = p →
          MvPolynomial.eval v F = 0}
    Nonempty (X ≃ₜ ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)) ∧
      SmoothOfRelativeDimension 4 ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom ∧
      IsProjective ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom := by
  refine ⟨cubicFourfoldComplexPointsHomeomorph F hF hhom hsmooth, ?_, ?_⟩
  · exact HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  · exact HodgeAtoms.cubicHypersurface_isProjective F hF hhom hsmooth
