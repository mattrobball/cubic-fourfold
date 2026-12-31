module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
import all HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The existential body of `DifferentialsDescend` gives compatibility with descent: maps `x`
and `y` from the pullbacks of the differentials to the relative differentials of `TX` over `B`,
both isomorphisms given by pullback of functions along `p` and `a`, intertwining the map to the
differentials with the descent isomorphism. -/
theorem DifferentialsDescend.exists_intro {S : Scheme.{u}} {X TX B : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hTX : IsDeligneMumford TX) (hB : IsDeligneMumford B)
    (p a : StackInGroupoids.Hom TX X)
    (t : StackInGroupoids.Hom X (schemeStack S)) (t' : StackInGroupoids.Hom TX B)
    {K : DerivedCategory (DifferentialStackModules X)}
    (κ : K ⟶ dmDegreeZero (dmBaseDifferentials hX t))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (H : ∃ (x : (dmModulePullback p hX hTX).obj (dmBaseDifferentials hX t) ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism t' hB hTX).structureMap).1)
      (y : (dmModulePullback a hX hTX).obj (dmBaseDifferentials hX t) ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism t' hB hTX).structureMap).1),
      IsIso x ∧ IsIso y ∧
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX hB hTX t t' p x ∧
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX hB hTX t t' a y ∧
      (dmStackDerivedPullback p hX hTX).map κ ≫ dmDegreeZeroPullback p hX hTX _ ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules TX) 0).map x =
        δ.hom ≫ (dmStackDerivedPullback a hX hTX).map κ ≫ dmDegreeZeroPullback a hX hTX _ ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules TX) 0).map y) :
    DifferentialsDescend hX hTX hB p a t t' κ δ :=
  H

end HodgeAtoms
