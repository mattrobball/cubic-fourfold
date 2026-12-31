module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent
public import Hironaka.Scheme.Modules.IdealSheafFinite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- The kernel ideal of every closed immersion into complex projective space over `ℂ` is a
coherent module on the ambient projective space. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child3"]
theorem closed_immersion_kernel_ideal_coherent
    (N : ℕ) {X : Scheme}
    (i : X ⟶ ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
    [IsClosedImmersion i] : SheafOfModules.IsCoherent i.ker.toModules := by
  have : SmoothOfRelativeDimension N
      (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ))) :=
    projective_space_smooth_relative_dimension N
  have : IsLocallyNoetherian (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
  have : i.ker.toModules.IsFinitePresentation := i.ker.isFinitePresentation_toModules
  exact (locally_noetherian_qc_module_iff_coherent i.ker.toModules).2
    ⟨inferInstance, inferInstance⟩

end HodgeAtoms

end
