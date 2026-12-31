module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.pullbackModelComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.pullbackModelComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPushforwardModelIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedPushforwardModelIso
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
import all HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentStandardModel
public import StacksFrontier.Homology.DerivedCategory.ModelComparisonTransport
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.PullbackPushforwardAdjunction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_ringed_pullback_cochain_left_derived

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical comparison `schemeDerivedPullbackIsoRingedSpace f` carries the complex-level
derived pullback comparison of the ringed-space pullback to the total left derived counit of the
scheme-module derived pullback. -/
@[blueprint "HodgeAtoms.schemeDerivedPullbackIsoRingedSpace_hom_app_comp"]
theorem schemeDerivedPullbackIsoRingedSpace_hom_app_comp
    {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) :
    letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    (schemeDerivedPullbackIsoRingedSpace f).hom.app (DerivedCategory.Q.obj K) ≫
        (Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))).app K =
      (Functor.totalLeftDerivedCounit
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := X.Modules))
        (DerivedCategory.Q (C := Y.Modules))
        (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))).app K := by
  let _ : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard Y.Modules
  let _ : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard X.Modules
  let W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  let loc := DerivedCategory.instIsLocalizationCochainComplexIntQQuasiIsoUp (C := Y.Modules)
  let Q := DerivedCategory.Q (C := Y.Modules)
  let A := (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q (C := X.Modules)
  let has := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  let Lf := @Functor.totalLeftDerived _ _ _ _ _ _ A Q W loc has
  let αf := @Functor.totalLeftDerivedCounit _ _ _ _ _ _ A Q W loc has
  let Bf := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
  let βf := Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison
    (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f))
  have hB := HodgeAtoms.SchemeEtaleZariski.nativeDerivedPullbackIsLeftDerived f
  simpa only [NatTrans.id_app, Category.comp_id] using!
    @Functor.leftDerivedNatTrans_app _ _ _ _ _ _ Lf Bf A A Q αf βf W loc hB (𝟙 A) K

/-- Componentwise unfolding of `(stdPullbackModelIso f).hom`. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_hom_app"]
theorem stdPullbackModelIso_hom_app
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard _)) :
    (stdPullbackModelIso f).hom.app K =
      (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor.map
          ((schemeDerivedPullbackIsoRingedSpace f).hom.app K) ≫
        (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).hom.app K := by
  rfl

/-- Componentwise unfolding of `(stdPullbackModelIso f).inv`. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_inv_app"]
theorem stdPullbackModelIso_inv_app
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard _)) :
    (stdPullbackModelIso f).inv.app K =
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app K ≫
        (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor.map
          ((schemeDerivedPullbackIsoRingedSpace f).inv.app K) := by
  rfl

/-- Componentwise unfolding of `(derivedPushforwardModelIso f).hom` in terms of the ringed-space
pushforward model comparison. -/
@[blueprint "HodgeAtoms.derivedPushforwardModelIso_hom_app"]
theorem derivedPushforwardModelIso_hom_app
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :
    (derivedPushforwardModelIso f).hom.app K =
      (Stacks.StacksDraft.DerivedModel.derivedPushforwardModelIso f.toLRSHom.toShHom).hom.app K := by
  rfl

/-- Componentwise unfolding of `Scheme.Modules.rightDerivedPushforwardUnit f`. -/
@[blueprint "HodgeAtoms.rightDerivedPushforwardUnit_app"]
theorem rightDerivedPushforwardUnit_app
    {X Y : Scheme.{u}} (f : X ⟶ Y) (I : CochainComplex X.Modules ℤ) :
    (Scheme.Modules.rightDerivedPushforwardUnit f).app I =
      (@DerivedCategory.quotientCompQhIso Y.Modules _ _ (HasDerivedCategory.standard _)).inv.app
          (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        DerivedCategory.Qh.map
          (((Scheme.Modules.pushforward f).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).inv.app I) ≫
        (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit
          X.toRingedSpace Y.toRingedSpace f.toLRSHom.toShHom
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)).app
          ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj I) ≫
        (@Stacks.Duality.derivedPushforward X Y f
          (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)).map
          ((@DerivedCategory.quotientCompQhIso X.Modules _ _ (HasDerivedCategory.standard _)).hom.app
            I) := by
  simp only [Scheme.Modules.rightDerivedPushforwardUnit,
    Stacks.CategoryTheory.Functor.cochainRightDerivedUnit,
    NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc]
  rfl

end HodgeAtoms
