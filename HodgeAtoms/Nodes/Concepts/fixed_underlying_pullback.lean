module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option linter.style.haveILetI false in
/-- The derived pullback of the underlying obstruction morphism along the inclusion of the fixed
component is an isomorphism on `H⁰` and an epimorphism on `H⁻¹`. -/
theorem fixedUnderlyingPullback_homology_iso_epi :
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules D.fixedStack.X) 0).map
        ((dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).map
          D.theory.underlying.morphism)) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules D.fixedStack.X) (-1)).map
        ((dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).map
          D.theory.underlying.morphism)) := by
  have hE : (D.theory.E).IsLE 0 := by
    haveI := D.theory.underlying.boundedAbove
    show (DerivedCategory.Q.obj D.theory.underlying.resolution).IsLE 0
    infer_instance
  have hL : (D.theory.underlying.presentation.cotangentObject D.space.isDM.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack).IsLE 0 :=
    relativeDmCotangent_isLE _ _ _
  exact dmStackDerivedPullback_homology_iso_epi D.fixedInclusion.left D.space.isDM.1
    D.fixedStack_isDM.1 D.theory.underlying.morphism hE hL
    D.theory.underlying.isoH0 D.theory.underlying.epiHMinus1


end EquivariantFixedComponentData

end HodgeAtoms
