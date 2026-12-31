module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_of_compatible_derivations

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary conormal differential followed by the absolute comparison map satisfies the
smooth-chart conormal differential law. -/
@[blueprint "smooth_chart_conormal_law_of_absolute"]
theorem smoothChartConormalLawOfAbsolute
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hpTrue : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] (Ω : P.Modules)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L)) :
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    ∃ t : P.relativeDifferentials (ULift.{u} ℤ) ⟶ Ω,
      @IsSmoothChartConormalDifferential S hS P U p
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) a locP i _ Ω model
        ((ExistsUnique.exists (existsOrdinaryConormalDifferential
          (R := ULift.{u} ℤ) i)).choose ≫ (Scheme.Modules.pullback i).map t) ∧
      (let Z := Spec (.of (ULift.{u} ℤ))
       let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
       let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
       let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
       let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P)
         (S := schemeStack Z) (f := f_abs) hP hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
       let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
       let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
         hP hP hZ.isAlgebraicStack hS f_abs p (𝟙 _)
         (smoothChartAbsoluteDerivationTerminal p).choose
         (smoothChartAbsoluteDerivationTerminal p).choose_spec.some Aabs A locP locP).val
       let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
       let μet := presIso.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack P) hP).inv.app
         (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) (schemeStack Z) f_abs hP hZ.isAlgebraicStack Aabs locP) ≫ desc
       let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
         (specULiftZIsTerminal.from P) locP).exists.choose
       let gabs := (schemeEtaleZariskiModulePresheafMap
         ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
       ∀ (V : P.Opens) (x : Γ(P, V)),
         model.hom.app (op V) (ULift.up (t.app V ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
           gabs.app (op V) (babs.hom.app (op V) (ULift.up ((P.universalDerivation (ULift.{u} ℤ)).d x)))) := by
  letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  have hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
  obtain ⟨t, ht⟩ := smoothChartAbsoluteDerivationExistsT hS p hP hpTrue a Ω model
  refine ⟨t, ⟨fun R V eV v hv Q hQaff chart hchart r s er es => ?_⟩, ht⟩
  have hgpdP : IsGroupoidValued (schemeStack P).toSchPseudofunctor :=
    fun T => isGroupoid (yoneda.obj P) T
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) :=
    twoFibreProductFst_isRepresentableWith_of_groupoidValued hgpdP hv
  have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
      (chart.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v)) :=
    compositionRepresentableEtaleSmooth chart
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) hchart hfst
  have hrrep : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap r) :=
    isRepresentableWith_of_iso er hcomp
  haveI : Smooth r := schemeMap_smooth_of_isRepresentableSmooth r hrrep
  have hr : Flat r := inferInstance
  obtain ⟨e, he⟩ := smoothChartAbsoluteDerivationMIso hS p hP hpTrue a Ω model R V eV v hv Q
    chart hchart r s er es hr
  have hcompat : letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      ∀ (W : P.Opens) (x : Γ(P, W)),
        e.hom.app ((TopologicalSpace.Opens.map r.base).obj W)
            (r.pullbackSections Ω W (t.app W ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
          (Q.universalDerivation R).d (r.app W x) := by
    rw [he]
    exact smoothChartAbsoluteDerivationCompat hS p hP hpTrue a Ω model t ht R V eV v hv Q
      chart hchart r s er es hr
  have hM : IsAtM hS p hP a Ω model R V eV v Q chart r s er es hr (algebraicSpace_isDeligneMumford
      (AlgSpace.ofScheme.obj V)).isAlgebraicStack.nonempty_smoothAtlas.some e.hom := ⟨⟨he⟩⟩
  refine ⟨e, _, law_of_isAtL hS p hP a i Ω model R V eV v Q chart r s er es _ _ e hr
    (isAtL_of_isAtM hS p hP a Ω model R V eV v Q chart r s er es hr _ e.hom hM) ?_ ?_⟩
  · haveI : Flat r := hr
    unfold conormalCartesianMap
    infer_instance
  · exact @conormalDifferentialOfCompatibleDerivations (ULift.{u} ℤ) R _ _
      U _ P Q ⟨specULiftZIsTerminal.from P⟩ ⟨s ≫ eV.hom⟩ i _ _ r _ _
      (IsPullback.of_hasPullback r i) Ω t e.hom hcompat

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
