module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_arrow
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)

/-- On the slice presentation, the fixed arrow is the inclusion of the trivial
weight followed by the restricted obstruction arrow. -/
theorem fixedObstructionArrow_eq_slice (C : RelativeDmCotangentPresentation (Fₛ).toBase) :
    fixedObstructionArrow R C = ((Wₛ).split 1).i ≫ (eqToIso
        (C := DerivedCategory (DifferentialStackModules (Fₛ).X))
        (X := D.restrictedComplex)
        (Y := (dmStackDerivedPullback (X := D.space.toStackOver.X) (X' := (Fₛ).X)
          D.underlyingInclusion.left D.space.isDM.1 hFₛ).obj D.theory.E) D.restrictedComplex_spec).hom ≫
      dmTruncatedPullback (X := D.space.toStackOver.X) (Y := (Fₛ).X)
        D.underlyingInclusion.left D.space.isDM.1 hFₛ D.theory.phi ≫
      ((DerivedCategory.TStructure.t (C := DifferentialStackModules (Fₛ).X)).truncGE (-1)).map
        (RelativeDmCotangentDescent (X := D.space.toStackOver.X) (X' := (Fₛ).X)
          D.space.isDM.1 hFₛ hSₖ hSₖ D.space.toStackOver.toBase (Fₛ).toBase
          D.underlyingInclusion.left (𝟙 (schemeStack Sₖ).toSchPseudofunctor)
          (eqToIso (Over.w D.underlyingInclusion) ≪≫
            (Pseudofunctor.StrongTrans.rightUnitor (Fₛ).toBase).symm)
          D.theory.presentation C).val := by
  rfl

end HodgeAtoms
