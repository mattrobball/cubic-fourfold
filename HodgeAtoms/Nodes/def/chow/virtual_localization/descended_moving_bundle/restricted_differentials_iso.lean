module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.underlyingInclusion.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_differentials_iso.phi_trunc

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)

/-- The map from the restricted obstruction complex to the restricted differentials of `X` is an
isomorphism on cohomology in degree zero. -/
theorem TorusObstructionFixedData.isIso_homology_restrictedToDifferentials {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    IsIso ((DerivedCategory.homologyFunctor
      (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map D.restrictedToDifferentials) := by
  haveI hq : IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (D.theory.phi ≫ (existsUnique_dmTruncation_desc
        (dmCotangentToDifferentials (X := D.space.toStackOver) D.space.isDM.1
          D.theory.presentation)).exists.choose)) :=
    D.isIso_homology_phi_truncDesc
  haveI hpull : IsIso ((DerivedCategory.homologyFunctor
      (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map
      ((dmStackDerivedPullback D.underlyingInclusion.left D.space.isDM.1
          D.inclusion.isDM.1).map
        (D.theory.phi ≫ (existsUnique_dmTruncation_desc
          (dmCotangentToDifferentials (X := D.space.toStackOver) D.space.isDM.1
            D.theory.presentation)).exists.choose))) :=
    isIso_homologyFunctor_zero_dmStackDerivedPullback_map D.underlyingInclusion.left
      D.space.isDM.1 D.inclusion.isDM.1
      (Stack.perfectAmplitudeComplex_isLE_zero D.space.isDM.1 D.theory.E D.theory.perfect)
      (inferInstance : (dmDegreeZero (dmBaseDifferentials D.space.isDM.1
        D.space.toStackOver.toBase)).IsLE 0) _ hq
  haveI hdzp : IsIso ((DerivedCategory.homologyFunctor
      (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map
      (dmDegreeZeroPullback D.underlyingInclusion.left D.space.isDM.1 D.inclusion.isDM.1
        (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase))) :=
    isIso_homologyFunctor_zero_dmDegreeZeroPullback D.underlyingInclusion.left
      D.space.isDM.1 D.inclusion.isDM.1
      (dmBaseDifferentials D.space.isDM.1 D.space.toStackOver.toBase)
  haveI heq : IsIso (eqToHom D.restrictedComplex_spec) :=
    ⟨eqToHom D.restrictedComplex_spec.symm,
      by rw [eqToHom_trans]; exact eqToHom_refl _ _,
      by rw [eqToHom_trans]; exact eqToHom_refl _ _⟩
  haveI heqmap : IsIso ((DerivedCategory.homologyFunctor
      (DifferentialStackModules (OnBase D.inclusion.stack).X) 0).map
      (eqToHom D.restrictedComplex_spec)) :=
    Functor.map_isIso _ _
  rw [D.restrictedToDifferentials_eq, Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' heqmap (IsIso.comp_isIso' hpull hdzp)

end HodgeAtoms
