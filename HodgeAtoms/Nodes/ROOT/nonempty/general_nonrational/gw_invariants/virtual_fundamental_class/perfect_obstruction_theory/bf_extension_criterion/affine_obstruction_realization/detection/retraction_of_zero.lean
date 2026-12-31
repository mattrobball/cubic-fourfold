module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.diagonal_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChange_isDeligneMumford
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (Pseudofunctor.StrongTrans.app g (.mk (op T))).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 T)))


set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

/-- A vanishing direct obstruction to lifting the identity gives a retraction over S. -/
theorem affineObstruction_retraction_of_zero
    {U U' : Scheme.{u}} [IsAffine U] {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (i : U ⟶ U') (hi : IsSquareZeroThickening i)
    (q : Rep U ⟶ S.toSchPseudofunctor)
    (q' : Rep U' ⟶ S.toSchPseudofunctor)
    (γ : 𝟙 (Rep U) ≫ q ≅ schemeStackMap i ≫ q')
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) (𝟙 (Rep U) ≫ q))
    (B : RelativeDmCotangentPresentation
      (X := schemeStack U) (S := schemeStack U') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack U))]
    (hz : squareZeroObstructionClass (X := schemeStack U) (S := S) (schemeStack_isDeligneMumford U).isAlgebraicStack
      hS i hi q (𝟙 (Rep U)) q' γ A C₀ B = 0) :
    ∃ pr : U' ⟶ U, i ≫ pr = 𝟙 U ∧ Nonempty (schemeStackMap pr ≫ q ≅ q') := by
  let hU := schemeStack_isDeligneMumford U
  let hV := (schemeStack_isDeligneMumford U').isAlgebraicStack
  have hq := hasSeparatedUnramifiedDiagonal_schemeStack (U := U) (S := S) q hS
  have hX := (squareZeroBaseChange_isDeligneMumford hU.isAlgebraicStack hS q hq q').1
  let loc := smallEtaleHasDerivedCategory (twoFibreProductStack q q')
  let C : RelativeDmCotangentPresentation (X := twoFibreProductStack q q') (S := schemeStack U')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q') :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hX hV hV.nonempty_smoothAtlas.some
  obtain ⟨x⟩ := (affineObstruction_test_zero_iff hU hS i hi q hq (𝟙 (Rep U)) q' γ A C C₀ B).mp hz
  let pr : U' ⟶ U := x.fst.down.as
  refine ⟨pr, ?_, ?_⟩
  · exact Discrete.eq_of_hom x.iso.hom.fst
  have hpt : ((schemeStackMap pr).app ⟨op U'⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 U'))) = ULift.up (Discrete.mk pr) := by
    show ((schemeStackMap pr).app ⟨op U'⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U') (op U')).symm (𝟙 U')) =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op U')).symm pr
    rw [schemeStackMap_app_obj_point, Category.id_comp]
  refine ⟨(StackInGroupoids.yonedaEquiv U' S).functor.preimageIso ?_⟩
  change ((q.app ⟨op U'⟩).toFunctor.obj (((schemeStackMap pr).app ⟨op U'⟩).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 U'))))) ≅ TestPoint q' U'
  rw [hpt]
  exact (CategoricalPullback.π₂ _ _).mapIso x.iso

end HodgeAtoms.Stack
