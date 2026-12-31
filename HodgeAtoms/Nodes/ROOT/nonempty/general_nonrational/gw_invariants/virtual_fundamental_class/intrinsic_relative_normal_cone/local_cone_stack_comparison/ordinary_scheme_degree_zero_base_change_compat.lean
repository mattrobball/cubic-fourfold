module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_base_change_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_base_change_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_base_change_differential

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TopologicalSpace Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

private theorem ordinaryBaseChange_finish_of_sheaf
    {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U))
    (ηP : RingedToposMorphism (SmallRing P) (SmallRing Q))
    (commute : ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).comp (ε Q)).geometric.R ≅
      ((ε P).comp ηP).geometric.R)
    (ηTypes : Sheaf.moduleDirectImage ηP ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ ηP.geometric.R)
    (εPTypes : Sheaf.moduleDirectImage (ε P) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε P).geometric.R)
    (εQTypes : Sheaf.moduleDirectImage (ε Q) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε Q).geometric.R)
    {M₁ M₁' Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))}
    {M₂ Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    {Ω : P.Modules} {B : Q.Modules}
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P M₁)
    (b : uliftModulePresheaf.{u + 1} Q.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Q M₂)
    (g : M₁' ⟶ M₁) (γ₁ : M₁' ⟶ Ω₁) (γ₂ : M₂ ⟶ Ω₂) [IsIso γ₂]
    {m₁ : M₁ ⟶ (Sheaf.moduleDirectImage ηP).obj M₂}
    {m₂ : M₁' ⟶ (Sheaf.moduleDirectImage ηP).obj M₂}
    (diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage ηP).obj Ω₂)
    (d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₂)
    (e : (Scheme.Modules.pullback r).obj Ω ⟶ B)
    (y : Ω.val.obj (op U))
    (x₀' : (schemeEtaleZariskiModulePresheaf P M₁').obj (op U))
    (dy : B.val.obj (op ((Opens.map r.base).obj U)))
    (hηTypes : ηTypes = eqToIso (Sheaf.moduleDirectImage_comp_underlying ηP))
    (hεPTypes : εPTypes = eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε P)))
    (d₁_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing P) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₁) :
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let W := (Opens.map r.base).obj U
    let U' := op (AsSmall.equiv.functor.obj U)
    let W' := op (AsSmall.equiv.functor.obj W)
    let ringMapP :=
      (RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
        (ε P).structureMap
    let ringMapQ :=
      (RingedToposMorphism.ringedInverseDirectAdjunction (ε Q).geometric).homEquiv _ _
        (ε Q).structureMap
    let rRingη :=
      (RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _ ηP.structureMap
    (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
      b.inv.app (op W)
        ((rZ.geometric.R.map (εQTypes.inv.app M₂)).hom.app U'
          ((commute.inv.app (TQ.obj M₂)).hom.app U'
            (((ε P).geometric.R.map (ηTypes.hom.app M₂)).hom.app U'
              (((ε P).geometric.R.map (TP.map m₁)).hom.app U'
                ((εPTypes.app M₁).hom.hom.app U' (model.hom.app (op U) (ULift.up y)))))))) →
    (model.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap g).choose.app (op U) x₀') →
    (m₂ = g ≫ m₁) →
    (m₂ ≫ (Sheaf.moduleDirectImage ηP).map γ₂ = γ₁ ≫ diffMap) →
    (((Sheaf.moduleDirectImage (ε P)).map γ₁).val.app U' x₀' =
      ((ε P).geometric.R.map d₁_sh).hom.app U' (ringMapP.hom.app U' (ULift.up x))) →
    (d₁_sh ≫ TP.map diffMap ≫ ηTypes.hom.app Ω₂ =
      ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη) ≫
        ηP.geometric.R.map d₂_sh) →
    ((commute.inv.app ((sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q))).hom.app U'
        (((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
          (ringMapP.hom.app U' (ULift.up x))) =
      ringMapQ.hom.app W' (ULift.up (r.app U x))) →
    ((((Sheaf.moduleDirectImage (ε Q)).map γ₂).val.app W') (b.hom.app (op W) (ULift.up dy)) =
      (rZ.geometric.R.map (εQTypes.inv.app Ω₂)).hom.app U'
        (((rZ.comp (ε Q)).geometric.R.map d₂_sh).hom.app U'
          (ringMapQ.hom.app W' (ULift.up (r.app U x))))) →
    e.app (r ⁻¹ᵁ U) (r.pullbackSections Ω U y) = dy := by
  intro rZ TP TQ W U' W' ringMapP ringMapQ rRingη he hy hm hm₂ ha hsheaf hring hbW
  refine ordinarySchemeDegreeZeroModel_baseChange_finish r U x ηP commute ηTypes εPTypes εQTypes
    model b g γ₁ γ₂ diffMap d₂_sh e y x₀' dy he hy hm hm₂ ?_ hring hbW
  exact ordinaryBaseChange_finish_differential U x ηP ηTypes εPTypes hηTypes hεPTypes γ₁ diffMap
    d₁_sh d₂_sh x₀' ha hsheaf

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On schemes over affine bases, any Zariski module morphism `e : r* Ω ⟶ Ω_{Q/R₂}` satisfying
the degree-zero section comparison for `μ : Lr* K ⟶ L₂` sends the pullback of a section `y`
matching `H⁰(μ')(dx)` to the ordinary universal differential `d(r♯ x)`, whenever
`Lr*(μ') ≫ μ = ringedToposCotangentBaseChange g₁ g₂ ηZ ηP δ`. -/
@[blueprint "ordinary_scheme_degree_zero_base_change_compat"]
theorem ordinarySchemeDegreeZeroModel_baseChange_compat
    {R₁ R₂ : CommRingCat.{u}} {P Q Z V : Scheme.{u}}
    (eZ : Z ≅ Spec R₁) (eV : V ≅ Spec R₂)
    (f₁ : P ⟶ Z) (s : Q ⟶ V) (r : Q ⟶ P)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q)))]
    (ηZ : RingedToposMorphism (SmallRing Z) (SmallRing V))
    (δ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap f₁)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap r)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))))
      (ηZ.comp
        (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))))
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback (SmallRing P) (SmallRing Q)
      (inducedEtaleRingedToposMorphism (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback (SmallRing P) (SmallRing Q)
      (inducedEtaleRingedToposMorphism (schemeStackMap r)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))))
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
    (e : (Scheme.Modules.pullback r).obj Ω ⟶
      (@Scheme.relativeDifferentials R₂ _ Q ⟨s ≫ eV.hom⟩))
    (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U)) (y : Ω.val.obj (op U)) :
    letI : P.Over (Spec R₁) := ⟨f₁ ≫ eZ.hom⟩
    letI : Q.Over (Spec R₂) := ⟨s ≫ eV.hom⟩
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let ηP := inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ
    let F := Sheaf.modulePullback (SmallRing P) (SmallRing Q) ηP
    let D := dmStackDerivedPullback (schemeStackMap r) hP hQ
    let L₂ := dmEtaleCotangentComplex (schemeStackMap s) hQ hV
    let a := (ordinarySchemeDegreeZeroModel eZ f₁).exists.choose
    let b := (ordinarySchemeDegreeZeroModel eV s).exists.choose
    letI := hLim
    letI := hColim
    let C := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))).objPreimage K
    let k := (DerivedCategory.Q (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))).objObjPreimageIso K
    let h := (Sheaf.ringedToposTotalLeftPullback_structures _ _ ηP).2.2.choose_spec C 0
    let θ : ((H₀).obj (D.obj K)) ≅ F.obj ((H₀).obj K) :=
      ((H₀).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
        F.mapIso (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))) 0).app C).symm ≪≫ (H₀).mapIso k)
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ ηP
    let m₀ := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying ηP)
    let εPTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε P))
    let εQTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Q))
    let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
    let W := (Opens.map r.base).obj U
    let eP : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
    let U' := op (eP.functor.obj U)
    (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
      b.inv.app (op W)
        ((rZ.geometric.R.map (εQTypes.inv.app ((H₀).obj L₂))).hom.app U'
          ((commute.inv.app (TQ.obj ((H₀).obj L₂))).hom.app U'
            (((ε P).geometric.R.map (ηTypes.hom.app ((H₀).obj L₂))).hom.app U'
              (((ε P).geometric.R.map (TP.map m₀)).hom.app U'
                ((εPTypes.app ((H₀).obj K)).hom.hom.app U' (model.hom.app (op U) (ULift.up y)))))))) →
    (model.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap ((H₀).map μ')).choose.app (op U)
        (a.hom.app (op U) (ULift.up ((P.universalDerivation R₁).d x)))) →
    e.app (r ⁻¹ᵁ U) (r.pullbackSections Ω U y) =
      (Q.universalDerivation R₂).d (r.app U x) := by
  refine fun he hy => ?_
  obtain ⟨diffMap, hm₂_comm, hdiff_eval⟩ :=
    ringedToposCotangentBaseChange_degreeZero_factor
      (inducedEtaleRingedToposMorphism (schemeStackMap f₁)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)))
      (inducedEtaleRingedToposMorphism (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))
      ηZ _ δ hLim hColim K μ' μ hμ
  have : IsIso ((H₀).map (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique
        (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).structureMap).choose)) :=
    (cotangentDegreeZeroAugmentation_existsUnique
      (inducedEtaleRingedToposMorphism (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).structureMap).choose_spec.2.1
  have hγ₂ : IsIso ((H₀).map (DerivedCategory.Q.map
      (cotangentDegreeZeroAugmentation_existsUnique
        (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).structureMap).choose) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap s)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).structureMap).1) :=
    IsIso.comp_isIso' this inferInstance
  have key := ordinaryBaseChange_finish_of_sheaf r U x
    (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))
    (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)))))
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε P)))
    (eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Q)))
    model (ordinarySchemeDegreeZeroModel eV s).exists.choose ((H₀).map μ')
    (Ω₁ := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap f₁)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))).structureMap).1)
    (Ω₂ := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap s)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q))).structureMap).1)
  obtain ⟨γ, w, d₁, hγ, hw, hd₁, ha⟩ := ordinaryBaseChange_model_differential eZ f₁ U x
  obtain ⟨γ', w', d₂, hγ', hw', hd₂, hb⟩ :=
    ordinaryBaseChange_model_differential eV s ((Opens.map r.base).obj U) (r.app U x)
  subst hγ' hw'
  have hy' := hy.trans (congrArg _ hw.symm)
  have hm' : ((H₀).map μ' ≫ _) ≫ _ = γ ≫ diffMap := hm₂_comm.trans (by rw [hγ])
  with_reducible refine key γ _ diffMap d₂ e y w _ rfl rfl d₁ he hy' rfl hm' ha ?hsheaf ?hring ?hbW
  case hring => exact schemeEtaleZariski_ringMap_commute r U x
  case hbW => exact ordinaryBaseChange_target_transport r U d₂ _ _ hb
  case hsheaf =>
    subst hd₁ hd₂
    apply ObjectProperty.hom_ext
    ext T z
    exact hdiff_eval T z

end HodgeAtoms.Stack
