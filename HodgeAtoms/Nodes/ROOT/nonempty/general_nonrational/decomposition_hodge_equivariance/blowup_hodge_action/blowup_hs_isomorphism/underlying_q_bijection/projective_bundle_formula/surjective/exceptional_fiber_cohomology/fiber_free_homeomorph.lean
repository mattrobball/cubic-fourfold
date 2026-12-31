module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_free_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a free normal fiber of rank `k + 2` over `Spec ℂ`, standard complex projective
`k + 1`-space is homeomorphic to the complex points of the projective bundle of the dual
fiber module, by the homogeneous-coordinate map transported along the basis identification
of projective bundles. -/
theorem exceptionalFiberFreeHomeomorph (k : ℕ)
    (Nz : (Spec (CommRingCat.of ℂ)).Modules) [SheafOfModules.IsQuasicoherent Nz]
    (hNz : Scheme.Modules.isFiniteLocallyFree _ Nz)
    (φ : ProjectiveSpace (Fin (k + 2)) (Spec (CommRingCat.of ℂ)) ≅
      @Scheme.Modules.projectiveBundle _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)
    (hφπ : φ.hom ≫ @Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property =
      ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ))) :
    ∃ u : TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ
        ComplexPoint (Over.mk (@Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz) (HodgeAtoms.Stack.dualQuasicoherent (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))).property)),
      ∀ x, u x = Point.continuousMap (Over.homMk φ.hom hφπ)
        (projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1) x)) := by
  let uℙ : TauCeti.ComplexProjectiveSpace (k + 1) ≃ₜ
      ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (k + 2)) (Spec (CommRingCat.of ℂ)))) :=
    (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).trans
      (Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective projectivizationToComplexPoint
          ⟨projectivization_injective (k + 1),
            surjective_projectivizationToComplexPoint⟩)
        continuous_projectivizationToComplexPoint)
  refine ⟨uℙ.trans (Point.isoMapHomeomorph (Over.isoMk φ hφπ)), fun x => ?_⟩
  rfl

end HodgeAtoms
