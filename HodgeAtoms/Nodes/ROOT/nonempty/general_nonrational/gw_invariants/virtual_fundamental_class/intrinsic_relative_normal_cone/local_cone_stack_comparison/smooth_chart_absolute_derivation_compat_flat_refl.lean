module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat_flat


public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TopologicalSpace Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The flat case of the absolute derivation compatibility for a structure map `f₁ : P ⟶ Spec R₁`. -/
@[blueprint "smooth_chart_absolute_derivation_compat_flat_refl"]
theorem smoothChartAbsoluteDerivationCompat_flat_refl
    {R₁ R₂ : CommRingCat.{u}} {P Q V : Scheme.{u}}
    (eV : V ≅ Spec R₂)
    (f₁ : P ⟶ Spec R₁) (s : Q ⟶ V) (r : Q ⟶ P) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    {ηZ : RingedToposMorphism (SmallRing (Spec R₁)) (SmallRing V)}
    {δ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap f₁)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₁)))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap r)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))))
      (ηZ.comp
        (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))))}
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))))
    (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((H₀).obj K))
    (μ' : dmEtaleCotangentComplex (schemeStackMap f₁)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₁))) ⟶ K)
    (μ : (dmStackDerivedPullback (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).obj K ⟶
      dmEtaleCotangentComplex (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))
    (hμ :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
      let hZ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (Spec R₁))
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      (dmStackDerivedPullback (schemeStackMap r) hP hQ).map μ' ≫ μ =
        ringedToposCotangentBaseChange
          (inducedEtaleRingedToposMorphism (schemeStackMap f₁) hZ hP)
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hV hQ)
          ηZ (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ) δ)
    (U : P.Opens) (x : Γ(P, U)) (y : Ω.val.obj (op U)) :
    letI : P.Over (Spec R₁) := ⟨f₁⟩
    letI : Q.Over (Spec R₂) := ⟨s ≫ eV.hom⟩
    let a := (ordinarySchemeDegreeZeroModel (Iso.refl (Spec R₁)) f₁).exists.choose
    let b := (ordinarySchemeDegreeZeroModel eV s).exists.choose
    let m := ((flatSchemeDegreeZeroComparison r K
      (dmEtaleCotangentComplex (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))
      Ω (Q.relativeDifferentials R₂) model b).choose_spec.choose_spec μ).exists.choose
    (model.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map μ')).choose.app (op U)
        (a.hom.app (op U) (ULift.up ((P.universalDerivation R₁).d x)))) →
    m.app ((Opens.map r.base).obj U) (r.pullbackSections Ω U y) =
      (Q.universalDerivation R₂).d (r.app U x) := by
  exact smoothChartAbsoluteDerivationCompat_flat (Iso.refl (Spec R₁)) eV f₁ s r K Ω model μ' μ hμ U x y

end HodgeAtoms.Stack
