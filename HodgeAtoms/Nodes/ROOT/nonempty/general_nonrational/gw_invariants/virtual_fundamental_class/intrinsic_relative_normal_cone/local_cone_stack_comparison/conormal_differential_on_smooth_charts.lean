module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_of_compatible_derivations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option backward.isDefEq.respectTransparency false in
/-- Two equal small étale derived-category instances on an affine chart `Q` induce the same
degree-zero relative cotangent comparison morphism `r* Ω ⟶ Ω_{Q/R}`. -/
private theorem conormalChartLocQComparison
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P
        ((DerivedCategory.homologyFunctor _ 0).obj
          ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject hP hS)))
    (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (Q : Scheme.{u}) [IsAffine Q]
    (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
    (r : Q ⟶ P) (s : Q ⟶ V)
    (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
    (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s)
    (hr : Flat r)
    (loc₁ loc₂ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))))
    (hloc : loc₁ = loc₂) :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    let D := Q.relativeDifferentials R
    letI := hr
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let hA := hV.isAlgebraicStack
    let aV := hA.nonempty_smoothAtlas.some
    let pQ := schemeStackMap s
    let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v
    let τ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v
    let comm := @chartSquareCell (schemeStack Q).toSchPseudofunctor
      (twoFibreProductStack p v).toSchPseudofunctor (schemeStack P).toSchPseudofunctor
      (schemeStack V).toSchPseudofunctor S.toSchPseudofunctor
      chart ρ τ p v (schemeStackMap r) pQ (twoFibreProductComm.{u, u + 1} p v) er es
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pQ) hQ hA aV
    (letI := loc₁
     let μ :=
       (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
         hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP loc₁).val ≫
       (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ loc₁).inv
     let b := (@ordinarySchemeDegreeZeroModel R Q V eV s loc₁).exists.choose
     let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV loc₁
     ((@flatSchemeDegreeZeroComparison P Q r hr locP loc₁ L L' Ω D model b).choose_spec.choose_spec
       μ).exists.choose) =
    (letI := loc₂
     let μ :=
       (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack Q) (schemeStack V)
         hP hQ hS hA p pQ (schemeStackMap r) v comm A AQ locP loc₂).val ≫
       (@dmCotangentPresentationIso (schemeStack Q) (schemeStack V) hQ hV pQ AQ loc₂).inv
     let b := (@ordinarySchemeDegreeZeroModel R Q V eV s loc₂).exists.choose
     let L' := @dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) pQ hQ hV loc₂
     ((@flatSchemeDegreeZeroComparison P Q r hr locP loc₂ L L' Ω D model b).choose_spec.choose_spec
       μ).exists.choose) := by
  subst hloc
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The conormal differential from the degree-zero relative cotangent sheaf agrees
with the ordinary ideal differential on affine étale charts of a smooth base change. -/
@[blueprint "conormal_differential_on_smooth_charts"]
theorem conormalDifferentialOnSmoothCharts
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (_smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules) :
    let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a
    let L := A.cotangentObject hP hS
    ∀ (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L)),
    ∃ d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω,
      ∀ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
        (v : StackInGroupoids.Hom (schemeStack V) S)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (Q : Scheme.{u}) [IsAffine Q]
        (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
        (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
        (r : Q ⟶ P) (s : Q ⟶ V)
        (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
        (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s),
        let j := pullback.fst r i
        let g := pullback.snd r i
        let sq := IsPullback.of_hasPullback r i
        letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
        let D := Q.relativeDifferentials R
        let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
        ∃ (e : (Scheme.Modules.pullback r).obj Ω ≅ D) (hr : Flat r),
        letI := hr
        let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
        let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
        let hA := hV.isAlgebraicStack
        let aV := hA.nonempty_smoothAtlas.some
        let pQ := schemeStackMap s
        letI locQ := HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q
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
        e.hom = m ∧ IsIso (conormalCartesianMap sq) ∧
        (Scheme.Modules.pullback g).map d ≫
          (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
          (Scheme.Modules.pullback j).map e.hom =
        conormalCartesianMap sq ≫ d' := by
  refine fun model => ?_
  let absoluteBase : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  obtain ⟨t, charts⟩ := smoothChartAbsoluteDerivation hS p hP hp a Ω model
  let d := (ExistsUnique.exists
    (@existsOrdinaryConormalDifferential (ULift.{u} ℤ) _ U P absoluteBase i _)).choose
  refine ⟨d ≫ (Scheme.Modules.pullback i).map t, ?_⟩
  intro R V eV v hv Q hAffine chart hChart r s er es
  obtain ⟨e, hr, eHom, compatible⟩ := @charts R V eV v hv Q hAffine chart hChart r s er es
  refine Exists.intro e ?_
  refine Exists.intro hr ?_
  constructor
  · exact eHom.trans (conormalChartLocQComparison hS p hP a Ω model R V eV v Q chart r s er es hr
      _ (HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory Q)
      rfl)
  · constructor
    · let flat : Flat r := hr
      unfold conormalCartesianMap
      infer_instance
    · exact @conormalDifferentialOfCompatibleDerivations (ULift.{u} ℤ) R _ _
        U _ P Q absoluteBase ⟨s ≫ eV.hom⟩ i _ _ r _ _
        (IsPullback.of_hasPullback r i) Ω t e.hom compatible

end HodgeAtoms.Stack
