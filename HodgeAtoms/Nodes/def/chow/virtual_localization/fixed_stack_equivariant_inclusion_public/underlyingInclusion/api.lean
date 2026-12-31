module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The restriction map to the differentials of `X`, written through the derived pullback of
`E` and the canonical map `Li^*Ω_{X/k} ⟶ i^*Ω_{X/k}`. -/
theorem TorusObstructionFixedData.restrictedToDifferentials_eq {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    D.restrictedToDifferentials =
      eqToHom D.restrictedComplex_spec ≫
        ((dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1
            D.inclusion.isDM.1).map
          (D.theory.phi ≫ (existsUnique_dmTruncation_desc
            (dmCotangentToDifferentials (X := D.space.toStackOver) D.space.isDM.1
              D.theory.presentation)).exists.choose) ≫
          dmDegreeZeroPullback D.underlyingInclusion.left D.space.isDM.1
            D.inclusion.isDM.1 _) :=
  (Category.id_comp _).symm

end HodgeAtoms
