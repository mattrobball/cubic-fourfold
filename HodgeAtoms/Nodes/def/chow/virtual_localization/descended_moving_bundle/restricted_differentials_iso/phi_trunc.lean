module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_differentials_iso.trunc_desc

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The obstruction morphism followed by the canonical morphism from the truncated cotangent
complex to the differentials is an isomorphism on cohomology in degree zero. -/
theorem TorusObstructionFixedData.isIso_homology_phi_truncDesc {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (D.theory.phi ≫ (existsUnique_dmTruncation_desc
        (dmCotangentToDifferentials (X := D.space.toStackOver) D.space.isDM.1
          D.theory.presentation)).exists.choose)) := by
  haveI hphi := D.theory.isoH0
  haveI ht : IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (existsUnique_dmTruncation_desc
        (dmCotangentToDifferentials (X := D.space.toStackOver) D.space.isDM.1
          D.theory.presentation)).exists.choose) :=
    isIso_homologyFunctor_zero_dmTruncationDesc D.space.isDM.1 D.theory.presentation
  rw [Functor.map_comp]
  infer_instance

end HodgeAtoms
