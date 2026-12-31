module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_t
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option backward.isDefEq.respectTransparency false in
/-- The map from absolute differentials to the descended degree-zero model
agrees on pulled-back functions with the ordinary chart derivation. -/
@[blueprint "smooth_chart_absolute_derivation"]
theorem smoothChartAbsoluteDerivation
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules) :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    ∀ (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L)),
    letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
    let Ωabs := P.relativeDifferentials (ULift.{u} ℤ)
    ∃ t : Ωabs ⟶ Ω,
      ∀ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
        (v : StackInGroupoids.Hom (schemeStack V) S)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (Q : Scheme.{u}) [IsAffine Q]
        (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
        (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
        (r : Q ⟶ P) (s : Q ⟶ V)
        (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
        (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s),
        letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
        let D := Q.relativeDifferentials R
        ∃ (e : (Scheme.Modules.pullback r).obj Ω ≅ D) (hr : Flat r),
        letI := hr
        let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
        let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
        let hA := hV.isAlgebraicStack
        let aV := hA.nonempty_smoothAtlas.some
        let pQ := schemeStackMap s
        letI locQ := smallEtaleHasDerivedCategory (schemeStack Q)
        let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
        let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
        let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
          (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
          (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
          chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
        let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
        let μ :=
          (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
            hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP locQ).val ≫
          (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ locQ).inv
        let b := (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose
        let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV locQ
        let m :=
          ((@flatSchemeDegreeZeroComparison P Q r hr locP locQ L L' Ω D model b).choose_spec.choose_spec
            μ).exists.choose
        e.hom = m ∧
          ∀ (W : P.Opens) (x : Γ(P, W)),
            e.hom.app ((Opens.map r.base).obj W)
                (r.pullbackSections Ω W (t.app W ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
              (Q.universalDerivation R).d (r.app W x) := by
  refine fun model => ?_
  obtain ⟨t, ht⟩ := smoothChartAbsoluteDerivationExistsT hS p hP hp a Ω model
  refine ⟨t, ?_⟩
  intro R V eV v hv Q hQaff chart hchart r s er es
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
  obtain ⟨e, he⟩ := smoothChartAbsoluteDerivationMIso hS p hP hp a Ω model R V eV v hv Q
    chart hchart r s er es hr
  refine ⟨e, hr, he, ?_⟩
  rw [he]
  exact smoothChartAbsoluteDerivationCompat hS p hP hp a Ω model t ht R V eV v hv Q
    chart hchart r s er es hr

end HodgeAtoms.Stack
