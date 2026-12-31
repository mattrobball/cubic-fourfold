module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_descent_comp_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For a flat affine étale chart, the transported degree-zero map `m` sends
the pullback of `t(dx)` to the ordinary chart differential `d(r♯x)`, where
`t` is computed by the absolute cotangent comparison over `Spec ℤ`. -/
@[blueprint "smooth_chart_absolute_derivation_compat"]
theorem smoothChartAbsoluteDerivationCompat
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
    let Z := Spec (.of (ULift.{u} ℤ))
    let f_abs := schemeStackMap (specULiftZIsTerminal.from P)
    let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
    let hZalg := hZ.isAlgebraicStack
    let aZ := hZalg.nonempty_smoothAtlas.some
    let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f_abs) hP hZalg aZ
    let Labs := Aabs.cotangentObject hP hZalg
    let hterm := (smoothChartAbsoluteDerivationTerminal p).choose
    let ecell := (smoothChartAbsoluteDerivationTerminal p).choose_spec.some
    let desc := (@RelativeDmCotangentDescent (schemeStack P) (schemeStack Z) (schemeStack P) S
      hP hP hZalg hS f_abs p (𝟙 _) hterm ecell Aabs A locP locP).val
    let ι := dmDerivedPullbackIdentityIso (schemeStack P) hP
    let presIso := @dmCotangentPresentationIso (schemeStack P) (schemeStack Z) hP hZ f_abs Aabs locP
    let μet := presIso.hom ≫ ι.inv.app Labs ≫ desc
    let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{u} ℤ)) P Z (Iso.refl _)
      (specULiftZIsTerminal.from P) locP).exists.choose
    let gabs := (schemeEtaleZariskiModulePresheafMap
      ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
    ∀ (t : Ωabs ⟶ Ω),
      (∀ (U : P.Opens) (x : Γ(P, U)),
        model.hom.app (op U) (ULift.up (t.app U ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
          gabs.app (op U) (babs.hom.app (op U)
            (ULift.up ((P.universalDerivation (ULift.{u} ℤ)).d x)))) →
      ∀ (R : CommRingCat.{u}) (V : Scheme.{u}) (eV : V ≅ Spec R)
        (v : StackInGroupoids.Hom (schemeStack V) S)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (Q : Scheme.{u}) [IsAffine Q]
        (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
        (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
        (r : Q ⟶ P) (s : Q ⟶ V)
        (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) ≅ schemeStackMap r)
        (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) ≅ schemeStackMap s)
        (hr : Flat r),
        letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
        let D := Q.relativeDifferentials R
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
        ∀ (W : P.Opens) (x : Γ(P, W)),
          m.app ((Opens.map r.base).obj W)
              (r.pullbackSections Ω W (t.app W ((P.universalDerivation (ULift.{u} ℤ)).d x))) =
            (Q.universalDerivation R).d (r.app W x) := by
  intro A L model Ωabs Z f_abs hZ hZalg aZ Aabs Labs hterm ecell desc ι presIso μet babs gabs
  intro t ht R V eV v hv Q hQaff chart hchart r s er es hr
  intro D hQ hV hA aV pQ ρ τ comm AQ μ b L' m W x
  have := hr
  refine @flatSchemeDegreeZeroComparison_app_of_evaluation P Q r hr locP (smallEtaleHasDerivedCategory (schemeStack Q))
    L L' Ω D model b μ W _ _ _ ?_ (ht W x)
  exact @flatSchemeDegreeZeroEvaluation_of_baseChange (.of (ULift.{u} ℤ)) P Z (Iso.refl Z)
    (specULiftZIsTerminal.from P) hP hZ locP L Ω model μet W x
    _ R Q V eV r s hQ hV
    (smallEtaleHasDerivedCategory (schemeStack Q)) μ
    (⟨_, _, dmCotangentDescent_comp_baseChange
      (X := schemeStack P) (Z := schemeStack Z) (S := S) (Q := schemeStack Q) (V := schemeStack V)
      hP hZ hS hQ hV (f := f_abs) (p := p) (k := hterm) (r := schemeStackMap r) (pQ := pQ) (v := v)
      ecell comm Aabs A AQ⟩)

end HodgeAtoms.Stack
