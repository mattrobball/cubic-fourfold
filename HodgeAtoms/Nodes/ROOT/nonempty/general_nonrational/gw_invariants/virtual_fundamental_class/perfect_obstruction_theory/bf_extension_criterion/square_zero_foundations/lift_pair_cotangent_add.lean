module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChange_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPairSquare_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalCotangent_isLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_etale_diagonal_structure_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_pair_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_point
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

/-!
# Additivity of the cotangent maps of pairs of lifts

Three lifts of a square over a square-zero thickening give three squares to the relative diagonal of the base
change. After every map to a sheaf placed in degree `-1`, their cotangent maps add up.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')

set_option hygiene false in
set_option quotPrecheck false in
local notation "Y₀" => twoFibreProductStack p h'
set_option hygiene false in
set_option quotPrecheck false in
local notation "q₀" => (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h' :
  StackInGroupoids.Hom Y₀ (schemeStack T'))
set_option hygiene false in
set_option quotPrecheck false in
local notation "D₀" => twoFibreProductStack (X := Y₀) (Y := schemeStack T') (Z := Y₀) q₀ q₀
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₀" => (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q₀ :
  StackInGroupoids.Hom Y₀ D₀)
set_option hygiene false in
set_option quotPrecheck false in
local notation "t₀" => (squareZeroBaseChangedPoint i p g h' γ).1
set_option hygiene false in
set_option quotPrecheck false in
local notation "Universal₀" => (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
    (F := (Y₀).toSchPseudofunctor) (G := (schemeStack T').toSchPseudofunctor)
    (H := (Y₀).toSchPseudofunctor) q₀ q₀ (Y₀).toSchPseudofunctor).1 (𝟙 _) (𝟙 _)
    (Iso.refl ((𝟙 _) ≫ q₀))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Ydm" => (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1

include hi in
/-- Let `x`, `y`, `z` be lifts of a square over a square-zero thickening. The cotangent maps of the squares of
the pairs `(x, y)` and `(y, z)` to the relative diagonal add up to that of `(x, z)`, after every map to a
sheaf placed in degree `-1`. -/
@[blueprint "square_zero_lift_pair_cotangent_add"]
theorem squareZeroLiftPair_cotangentMap_add (hD : IsDeligneMumford D₀)
    (AΔ : RelativeDmCotangentPresentation (X := Y₀) (S := D₀) δ₀)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y₀)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (x y z : LiftOf i p g h' γ T T') (N : ModuleSheaves (schemeStack T))
    (π : dmEtaleCotangentComplex (X := schemeStack T) (S := schemeStack T') (schemeStackMap i)
        (SchemeDM T) (SchemeDM T') ⟶
      ((DerivedCategory.singleFunctor (ModuleSheaves (schemeStack T)) 0).obj N)⟦(1 : ℤ)⟧) :
    dmSquareZeroCotangentMap (X := Y₀) (S := D₀) Ydm hD i δ₀ t₀ (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose
          (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x y).choose_spec.choose AΔ B ≫ π +
        dmSquareZeroCotangentMap (X := Y₀) (S := D₀) Ydm hD i δ₀ t₀ (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y z).choose
          (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y z).choose_spec.choose AΔ B ≫ π =
      dmSquareZeroCotangentMap (X := Y₀) (S := D₀) Ydm hD i δ₀ t₀ (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x z).choose
          (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ x z).choose_spec.choose AΔ B ≫ π := by
  have hq := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').2
  obtain ⟨h₁, h₂⟩ := liftPairSquare_points i p g h' γ x y _ _ rfl HEq.rfl
  obtain ⟨h₃, h₄⟩ := liftPairSquare_points i p g h' γ y z _ _ rfl HEq.rfl
  obtain ⟨h₅, h₆⟩ := liftPairSquare_points i p g h' γ x z _ _ rfl HEq.rfl
  exact dmSquareZeroCotangentMap_comp_add (W := Y₀) (V := schemeStack T') (D := D₀) Ydm (SchemeDM T') hD q₀
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀)
    (@stackTwoFibreProductCartesianCell_isTwoCartesian.{u} Y₀ (schemeStack T') Y₀ q₀ q₀) δ₀
    (Universal₀).choose_spec.choose (Universal₀).choose_spec.choose_spec.choose i
    (dmEtaleDiagonalCotangent_isLE Ydm q₀ hq hD)
    (dmEtaleDiagonalStructureMap_isLocallySurjective Ydm q₀ hq hD)
    (squareZeroEtaleQuotient i hi).1 t₀ AΔ B _ _ _ (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose
    (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose
    (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ z).exists.choose _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ N π

end HodgeAtoms.Stack
