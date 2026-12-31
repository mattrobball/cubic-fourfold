module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_base_change_compat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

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
/-- The section equation of the flat degree-zero comparison may be read with the realization
maps applied one after another. -/
theorem flatSchemeDegreeZeroSectionSpec_nested {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := dmStackDerivedPullback (schemeStackMap r) hX hY
    ∀ (hLim : PreservesFiniteLimits F) (hColim : PreservesFiniteColimits F),
      letI := hLim
      letI := hColim
      let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K
      let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K
      let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose_spec C 0
      let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
        ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫ (H₀).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
      let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
      let εXTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε X))
      let εYTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Y))
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
      ∀ (e : (Scheme.Modules.pullback r).obj A ⟶ B),
        (∀ (U : X.Opens) (x : A.val.obj (op U)),
          let W := (Opens.map r.base).obj U
          let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (opens.functor.obj U)
          let x₀ := a.hom.app (op U) (ULift.up x)
          let x₁ := (ε X).geometric.R.map (TX.map m)
            |>.hom.app U'
            ((εXTypes.app ((H₀).obj K)).hom.hom.app U' x₀)
          let x₂ := (ε X).geometric.R.map (ηTypes.hom.app ((H₀).obj L))
            |>.hom.app U' x₁
          let x₃ := (commute.inv.app (TY.obj ((H₀).obj L))).hom.app U' x₂
          let x₄ := rZ.geometric.R.map (εYTypes.inv.app ((H₀).obj L))
            |>.hom.app U' x₃
          ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
            b.inv.app (op W) x₄) →
        ∀ (U : X.Opens) (y : A.val.obj (op U)),
          let W := (Opens.map r.base).obj U
          let eP : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (eP.functor.obj U)
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
            b.inv.app (op W)
              ((rZ.geometric.R.map (εYTypes.inv.app ((H₀).obj L))).hom.app U'
                ((commute.inv.app (TY.obj ((H₀).obj L))).hom.app U'
                  (((ε X).geometric.R.map (ηTypes.hom.app ((H₀).obj L))).hom.app U'
                    (((ε X).geometric.R.map (TX.map m)).hom.app U'
                      ((εXTypes.app ((H₀).obj K)).hom.hom.app U' (a.hom.app (op U) (ULift.up y)))))))) := by
  intro hX hY η F D hLim hColim C k h θ adj rZ ηTypes εXTypes εYTypes TX TY commute m
  generalize m = m'
  clear m μ adj θ h k C hColim hLim D F
  intro e hs U y
  refine (hs U y).trans ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  refine congrArg _ ?_
  exact rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem flatSchemeDegreeZeroComparison_app_of {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (U : X.Opens) (y : A.val.obj (op U)) (hyp : Prop)
    (z : Γ(B, (Opens.map r.base).obj U))
    (H : 
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := dmStackDerivedPullback (schemeStackMap r) hX hY
    ∀ (hLim : PreservesFiniteLimits F) (hColim : PreservesFiniteColimits F),
      letI := hLim
      letI := hColim
      let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K
      let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K
      let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose_spec C 0
      let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
        ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫ (H₀).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
      let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
      let εXTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε X))
      let εYTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Y))
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
      ∀ (e : (Scheme.Modules.pullback r).obj A ⟶ B),
        (let W := (Opens.map r.base).obj U
          let eP : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (eP.functor.obj U)
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
            b.inv.app (op W)
              ((rZ.geometric.R.map (εYTypes.inv.app ((H₀).obj L))).hom.app U'
                ((commute.inv.app (TY.obj ((H₀).obj L))).hom.app U'
                  (((ε X).geometric.R.map (ηTypes.hom.app ((H₀).obj L))).hom.app U'
                    (((ε X).geometric.R.map (TX.map m)).hom.app U'
                      ((εXTypes.app ((H₀).obj K)).hom.hom.app U' (a.hom.app (op U) (ULift.up y))))))))) →
        hyp → e.app ((Opens.map r.base).obj U) (r.pullbackSections A U y) = z) :
    hyp → (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose).app
      ((Opens.map r.base).obj U) (r.pullbackSections A U y) = z :=
  H (flatSchemeDegreeZeroComparison r K L A B a b).choose
    (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
    ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose
    (flatSchemeDegreeZeroSectionSpec_nested r K L A B a b μ (flatSchemeDegreeZeroComparison r K L A B a b).choose
      (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
      ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose
      ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose_spec U y)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero map given by the flat comparison for `μ` sends the pullback of a section
matching `H⁰(μ')(dx)` to `d(r♯x)`, when `Lr*(μ') ≫ μ` is the cotangent base change map. -/
@[blueprint "smooth_chart_absolute_derivation_compat_flat"]
theorem smoothChartAbsoluteDerivationCompat_flat
    {R₁ R₂ : CommRingCat.{u}} {P Q Z V : Scheme.{u}}
    (eZ : Z ≅ Spec R₁) (eV : V ≅ Spec R₂)
    (f₁ : P ⟶ Z) (s : Q ⟶ V) (r : Q ⟶ P) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    {ηZ : RingedToposMorphism (SmallRing Z) (SmallRing V)}
    {δ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap f₁)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z))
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
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)) ⟶ K)
    (μ : (dmStackDerivedPullback (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).obj K ⟶
      dmEtaleCotangentComplex (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)))
    (hμ :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
      let hZ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      (dmStackDerivedPullback (schemeStackMap r) hP hQ).map μ' ≫ μ =
        ringedToposCotangentBaseChange
          (inducedEtaleRingedToposMorphism (schemeStackMap f₁) hZ hP)
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hV hQ)
          ηZ (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ) δ)
    (U : P.Opens) (x : Γ(P, U)) (y : Ω.val.obj (op U)) :
    letI : P.Over (Spec R₁) := ⟨f₁ ≫ eZ.hom⟩
    letI : Q.Over (Spec R₂) := ⟨s ≫ eV.hom⟩
    let a := (ordinarySchemeDegreeZeroModel eZ f₁).exists.choose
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
  intro a b m
  exact flatSchemeDegreeZeroComparison_app_of r K _ Ω _ model b μ U y _ _
    (fun hLim hColim e he hy => ordinarySchemeDegreeZeroModel_baseChange_compat eZ eV f₁ s r ηZ δ
      hLim hColim K Ω model μ' μ hμ e U x y he hy)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For a flat morphism `r : Y ⟶ X` and a map `μ : Lr* K ⟶ L`: every module map `e : r* A ⟶ B` whose
adjoint has at the section `y` the value that `H⁰(μ)` prescribes sends the pullback of `y` to `z`,
provided `hyp` holds. It is a structure so that users compare its arguments, never its long body. -/
structure FlatSchemeDegreeZeroEvaluation {X Y : Scheme.{u}} (r : Y ⟶ X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (U : X.Opens) (y : A.val.obj (op U)) (hyp : Prop)
    (z : Γ(B, (Opens.map r.base).obj U)) : Prop where
  /-- The evaluation statement written out. -/
  eval :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := dmStackDerivedPullback (schemeStackMap r) hX hY
    ∀ (hLim : PreservesFiniteLimits F) (hColim : PreservesFiniteColimits F),
      letI := hLim
      letI := hColim
      let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objPreimage K
      let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).objObjPreimageIso K
      let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ η).2.2.choose_spec C 0
      let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
        ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫ (H₀).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
      let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
      let εXTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε X))
      let εYTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Y))
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
      ∀ (e : (Scheme.Modules.pullback r).obj A ⟶ B),
        (let W := (Opens.map r.base).obj U
          let eP : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (eP.functor.obj U)
          (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
            b.inv.app (op W)
              ((rZ.geometric.R.map (εYTypes.inv.app ((H₀).obj L))).hom.app U'
                ((commute.inv.app (TY.obj ((H₀).obj L))).hom.app U'
                  (((ε X).geometric.R.map (ηTypes.hom.app ((H₀).obj L))).hom.app U'
                    (((ε X).geometric.R.map (TX.map m)).hom.app U'
                      ((εXTypes.app ((H₀).obj K)).hom.hom.app U' (a.hom.app (op U) (ULift.up y))))))))) →
        hyp → e.app ((Opens.map r.base).obj U) (r.pullbackSections A U y) = z

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The map chosen by the flat degree-zero comparison sends the pullback of `y` to `z` when the
evaluation property holds. -/
theorem flatSchemeDegreeZeroComparison_app_of_evaluation {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (U : X.Opens) (y : A.val.obj (op U)) (hyp : Prop)
    (z : Γ(B, (Opens.map r.base).obj U))
    (H : FlatSchemeDegreeZeroEvaluation r K L A B a b μ U y hyp z) :
    hyp → (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose).app
      ((Opens.map r.base).obj U) (r.pullbackSections A U y) = z :=
  flatSchemeDegreeZeroComparison_app_of r K L A B a b μ U y hyp z H.eval

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The evaluation property for the ordinary differentials: if `Lr*(μ') ≫ μ` is a cotangent base
change map and `y` corresponds under `H⁰(μ')` to `dx`, the value is `d(r♯x)`. -/
theorem flatSchemeDegreeZeroEvaluation_of_baseChange
    {R₁ : CommRingCat.{u}} {P Z : Scheme.{u}} (eZ : Z ≅ Spec R₁) (f₁ : P ⟶ Z)
    (hP : IsDeligneMumford (schemeStack P)) (hZ : IsDeligneMumford (schemeStack Z))
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))) (Ω : P.Modules)
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj L))
    (μet : dmEtaleCotangentComplex (schemeStackMap f₁) hP hZ ⟶ L)
    (W : P.Opens) (x : Γ(P, W)) (y : Γ(Ω, W))
    {R : CommRingCat.{u}} {Q V : Scheme.{u}} (eV : V ≅ Spec R) (r : Q ⟶ P) (s : Q ⟶ V)
    (hQ : IsDeligneMumford (schemeStack Q)) (hV : IsDeligneMumford (schemeStack V))
    [locQ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    (μ : (dmStackDerivedPullback (schemeStackMap r) hP hQ).obj L ⟶
      dmEtaleCotangentComplex (schemeStackMap s) hQ hV)
    (hmu : ∃ (ηZ : CategoryTheory.Sheaf.RingedToposMorphism (SmallRing Z) (SmallRing V))
      (δ : CategoryTheory.Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism (schemeStackMap f₁) hZ hP).comp
          (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ))
        (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap s) hV hQ))),
      (dmStackDerivedPullback (schemeStackMap r) hP hQ).map μet ≫ μ =
        ringedToposCotangentBaseChange (inducedEtaleRingedToposMorphism (schemeStackMap f₁) hZ hP)
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hV hQ) ηZ
          (inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ) δ) :
    letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    FlatSchemeDegreeZeroEvaluation r L (@dmEtaleCotangentComplex (schemeStack Q) (schemeStack V) (schemeStackMap s) hQ hV locQ)
      Ω (Q.relativeDifferentials R) model
      (@ordinarySchemeDegreeZeroModel R Q V eV s locQ).exists.choose μ W y
      (letI : P.Over (Spec R₁) := ⟨f₁ ≫ eZ.hom⟩
      let babs := (@ordinarySchemeDegreeZeroModel R₁ P Z eZ f₁ locP).exists.choose
      let gabs := (schemeEtaleZariskiModulePresheafMap
        ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
      model.hom.app (op W) (ULift.up y) =
        gabs.app (op W) (babs.hom.app (op W) (ULift.up ((P.universalDerivation R₁).d x))))
      ((Q.universalDerivation R).d (r.app W x)) := by
  obtain ⟨ηZ, δ, hmu⟩ := hmu
  exact ⟨fun hLim hColim e he hy => ordinarySchemeDegreeZeroModel_baseChange_compat
    eZ eV f₁ s r ηZ δ hLim hColim L Ω model μet μ hmu e W x y he hy⟩

end HodgeAtoms.Stack
