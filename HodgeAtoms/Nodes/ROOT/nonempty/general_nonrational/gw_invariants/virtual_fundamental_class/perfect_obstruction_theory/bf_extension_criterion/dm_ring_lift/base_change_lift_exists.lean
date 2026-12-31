module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.lift_of_base_change_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_lift_of_ring_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_ring_lift_exists

/-!
# Lifts of a square from a vanishing cotangent map of the base change

Let `T ⟶ T'` be a square-zero thickening of an affine scheme and let a square map it to `p : X ⟶ S`.
If the cotangent map of the point of `X ×_S T'` over `T`, followed by the map to the conormal sheaf,
vanishes, the square has a lift.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (Pseudofunctor.StrongTrans.app g (.mk (op T))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))

set_option backward.isDefEq.respectTransparency false in
/-- Let `i : T ⟶ T'` be a square-zero thickening of an affine scheme, `p : X ⟶ S` a morphism of
stacks whose base change `X ×_S T'` is Deligne-Mumford, and consider a square from `i` to `p`. If the
cotangent map of the square given by the point of `X ×_S T'` over `T`, followed by the truncation to
the conormal sheaf, vanishes, the square from `i` to `p` has a lift. -/
@[blueprint "square_zero_lift_of_base_change_cotangent_map_zero"]
theorem squareZeroLift_nonempty_of_cotangentMap_eq_zero
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') (hY : IsDeligneMumford (twoFibreProductStack p h'))
    (C : RelativeDmCotangentPresentation (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (twoFibreProductStack p h'))]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (h0 : dmSquareZeroCotangentMap (X := twoFibreProductStack p h') (S := schemeStack T')
        hY (SchemeDM T') i (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')
        (squareZeroBaseChangedPoint i p g h' γ).1 (Pseudofunctor.StrongTrans.id (Rep T'))
        ((squareZeroBaseChangedPoint i p g h' γ).2.2 ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap i)).symm) C B ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
      (cotangentSquareZeroQuotientTruncation
        (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).structureMap
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom = 0) :
    Nonempty (squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
      (squareZeroFibreComparison i p g h' γ)) := by
  haveI : IsClosedImmersion i := hi.1
  obtain ⟨s, hs, hs'⟩ := exists_ringLift_of_dmSquareZeroCotangentMap_eq_zero
    (X := twoFibreProductStack p h') (S := schemeStack T') hY (SchemeDM T') i hi _ _ _ _ C B h0
  obtain ⟨y, ⟨r⟩, ⟨e⟩⟩ := exists_lift_of_ringLift (Y := twoFibreProductStack p h') hY i ⟨2, hi.2⟩
    _ _ _ s hs hs'
  exact squareZeroLift_nonempty_of_point i p g h' γ y r e

end HodgeAtoms.Stack
