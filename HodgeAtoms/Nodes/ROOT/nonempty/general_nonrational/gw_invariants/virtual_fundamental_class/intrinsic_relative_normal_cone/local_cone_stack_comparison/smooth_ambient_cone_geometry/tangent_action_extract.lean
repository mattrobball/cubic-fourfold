module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.exists_smooth_chart_conormal_compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_action_exists

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

namespace HodgeAtoms.Stack

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))
local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option quotPrecheck false in
local notation "DerivedInstance" R:arg =>
  MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))


/-- A closed immersion into a scheme smooth over an algebraic stack has a finite locally free
degree-zero cotangent model, a smooth-chart conormal differential and a tangent translation
action on its normal cone, stated in continuation-passing form. -/
theorem extractTangentAction
    {B : Scheme.{0}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X) (hSmoothOver : IsSmoothOver S)
    (hAtlasLFT : ∃ A : SmoothAtlas S.X.toSchPseudofunctor,
      LocallyOfFiniteType (S.str ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
        (show ULift.{1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))))
    (P U : Over B) [LocallyOfFiniteType P.hom] [LocallyOfFiniteType U.hom]
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (pBase : Pseudofunctor.StrongTrans.Modification (p.vcomp S.toBase) (schemeStackMap P.hom))
    (i : U ⟶ P) [IsClosedImmersion i.left]
    (a : SmoothAtlas S.X.toSchPseudofunctor) {Z : Prop}
    (ofAction :
      let RP := ringCatSheaf (SmallRing P.left)
      letI := derivedSheafLocallySmall.{1} RP
      letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P.left) (S := S.X) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P.left) S.X
        p hP hS A locP
      ∀ (Ω : P.left.Modules)
        (_ : Scheme.Modules.isFiniteLocallyFree P.left Ω)
        (model : uliftModulePresheaf.{1} P.left.ringCatSheaf.obj Ω.val ≅
          schemeEtaleZariskiModulePresheaf P.left ((DerivedCategory.homologyFunctor _ 0).obj L))
        (d : (Scheme.Hom.conormal i.left).obj ⟶ (Scheme.Modules.pullback i.left).obj Ω)
        (_ : @IsSmoothChartConormalDifferential S.X hS P.left U.left p hP a locP i.left _ Ω model d)
        (hV : Scheme.Modules.isFiniteLocallyFree U.left ((Scheme.Modules.pullback i.left).obj Ω))
        (act : DualTotal ⟨(Scheme.Modules.pullback i.left).obj Ω, hV⟩ ⨯
          (Over.mk i.left.normalConeToBase) ⟶ (Over.mk i.left.normalConeToBase))
        (j : yoneda.obj (Over.mk i.left.normalConeToBase) ⟶
          LinearForms (Scheme.Hom.conormal i.left).obj (UnitModule U.left)),
        IsNormalConeTangentAction i.left
          (HodgeAtoms.normalConeAmbientGluingIso i.left)
          j ⟨(Scheme.Modules.pullback i.left).obj Ω, hV⟩ d act → Z) : Z := by
  let RP := ringCatSheaf (SmallRing P.left)
  have := derivedSheafLocallySmall.{1} RP
  let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := DerivedInstance RP
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P.left)
  have hpTrue : IsRepresentableWith (fun _ _ _ => True) p := by
    refine ⟨hp.1, hp.2.1, fun T t => ?_⟩
    obtain ⟨R, _⟩ := hp.2.2 T t
    exact ⟨R, trivial⟩
  obtain ⟨Ω, hΩ, ⟨model⟩⟩ := smoothSchemeCotangentDegreeZero hS p hP hp hpTrue a
  obtain ⟨d, chartIso, hcompat⟩ :=
    existsSmoothChartConormalCompatible hS p hP hp hpTrue a i.left Ω model
  have hV : Scheme.Modules.isFiniteLocallyFree U.left
      ((Scheme.Modules.pullback i.left).obj Ω) := by
    have h := ((FiniteLocallyFreeSheaf.pullback i.left).obj ⟨Ω, hΩ⟩).2
    rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  have hlaw : IsSmoothChartConormalDifferential hS p hP a i.left Ω model d := by
    refine ⟨fun R V eV v hv Q _ chart hc r s er es => ?_⟩
    obtain ⟨aV, h⟩ := hcompat.compatible R V eV v hv Q chart hc r s er es
    exact ⟨chartIso.isoAt R V eV v hv Q chart hc r s er es, aV, h⟩
  obtain ⟨j, act, _, _, _, hact⟩ :=
    normalConeTangentActionExists hS p hP hp hpTrue a i.left Ω hV d
      (fun R V eV v hv Q _ chart hc r s er es => by
        obtain ⟨_, h⟩ := hcompat.compatible R V eV v hv Q chart hc r s er es
        exact ⟨h.flat, chartIso.isoAt R V eV v hv Q chart hc r s er es, h.conormal_comp⟩)
  exact ofAction Ω hΩ model d hlaw hV act j hact

end HodgeAtoms.Stack
