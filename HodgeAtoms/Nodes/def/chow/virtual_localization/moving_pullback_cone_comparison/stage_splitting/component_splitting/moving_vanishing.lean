module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.restricted_truncated_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_descended_moving_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_obstruction_arrow
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.moving_zero
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.linearization_squares
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.cotangent_equivariant
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.coordinate_isogeny.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_homology
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_splitting.component_splitting.moving_vanishing.arrow_invariant

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local irreducible] instCategoryDerivedCategory TauCeti.Stack.twoFiberProduct.snd TauCeti.Stack.twoFiberProduct.fst
attribute [local irreducible] dmStackDerivedPullback splitTorusOver
attribute [local irreducible] StackOver.ofSlice groupSchemeActionProjectionPseudofunctor
variable {k : Type} [Field k] {D : TorusObstructionFixedData k} (R : MovingBundleResolution D)

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "hSₖ" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "Tₛ" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Fₛ" => (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1 D.inclusion.stack.property.2)
local notation "hFₛ" => (D.inclusion.isDM.1)
local notation "Wₛ" => (R.moving.weights)
local notation "aₛ" => (trivialDmStackGroupAction Tₛ D.inclusion.stack)
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin 1))
local notation "Bs" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ :
    StackOver (Spec (CommRingCat.of k)))
local notation "hTX" =>
  groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1
local notation "hTF" => groupSchemeActionProduct_isDeligneMumford Tₛ Fₛ hFₛ
local notation "hBs" => schemeStack_isDeligneMumford (Spec (CommRingCat.of k))
local notation "prX" => groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver
local notation "prF" => groupSchemeActionProjectionPseudofunctor (Tₛ).X Fₛ
local notation "iₛ" => D.underlyingInclusion.left
local notation "cellₛ" => (eqToIso (Over.w D.underlyingInclusion) ≪≫
  (Pseudofunctor.StrongTrans.rightUnitor (Fₛ).toBase).symm)

/-- The obstruction arrow of the ambient stack, restricted to the fixed stack, vanishes on the moving
part: the cotangent complex of the fixed stack has weight zero. -/
theorem MovingBundleResolution.movingIncl_comp_restrictedArrow
    (C : RelativeDmCotangentPresentation (Fₛ).toBase) :
    (Wₛ).movingIncl ≫ (eqToIso
        (C := DerivedCategory (DifferentialStackModules (Fₛ).X))
        (X := D.restrictedComplex)
        (Y := (dmStackDerivedPullback (X := D.space.toStackOver.X) (X' := (Fₛ).X)
          iₛ D.space.isDM.1 hFₛ).obj D.theory.E) D.restrictedComplex_spec).hom ≫
      dmTruncatedPullback (X := D.space.toStackOver.X) (Y := (Fₛ).X)
        D.underlyingInclusion.left D.space.isDM.1 hFₛ D.theory.phi ≫
      ((DerivedCategory.TStructure.t (C := DifferentialStackModules (Fₛ).X)).truncGE (-1)).map
        (RelativeDmCotangentDescent (X := D.space.toStackOver.X) (X' := (Fₛ).X)
          D.space.isDM.1 hFₛ hSₖ hSₖ D.space.toStackOver.toBase (Fₛ).toBase
          D.underlyingInclusion.left (𝟙 (schemeStack Sₖ).toSchPseudofunctor)
          (eqToIso (Over.w D.underlyingInclusion) ≪≫
            (Pseudofunctor.StrongTrans.rightUnitor (Fₛ).toBase).symm)
          D.theory.presentation C).val = 0 := by
  let hTS := groupSchemeActionProduct_isDeligneMumford D.torus.val Bs hBs
  let CX : RelativeDmCotangentPresentation D.structureMap.onProduct :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hTX hTS.isAlgebraicStack
      hTS.isAlgebraicStack.nonempty_smoothAtlas.some
  have eqv := D.theory.equivariant CX
  rw [dmCotangentActionDescent_descentIso] at eqv
  have step' := movingIncl_comp_restricted_of_iso (K := D.theory.E) (K' := D.restrictedComplex) (S := Sₖ) (G := D.torus.val.X)
    (X := D.space.toStackOver) D.inclusion.stack D.structureMap D.baseAction_trivial
    hFₛ D.space.isDM.1 hTX hSₖ hTS.isAlgebraicStack D.theory.presentation CX C D.flat
    ((splitTorusOverSpecIso k (ULift.{0} (Fin 1))).hom ≫ D.isogeny).hom.hom iₛ cellₛ
    D.theory.phi D.theory.descent.descentIso eqv
  have st₁ := step' D.restrictedComplex_spec
  have st₂ := st₁ R.moving.descent
  have st₃ := st₂ R.moving.weights
  refine st₃ ?iso ?he ?coord ?hc ?hs
  case iso => exact R.moving.restrictedDescentIso D
  case coord => exact D.coordinateIsogeny
  case he => with_reducible exact R.moving.restrictedDescentIso_eq D
  case hc => exact D.coordinateIsogeny_eq
  case hs => with_reducible exact R.descent_restricted

end HodgeAtoms
