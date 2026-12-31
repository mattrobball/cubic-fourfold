module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.etale_zariski_pullback_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.section_map_comparison.section_eq_to_iso_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_pullback_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.etale_zariski_mate_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.lifted_section_eq_is_iso

public noncomputable section

open TopologicalSpace CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

private def isoSheafLift (Z : Scheme.{u}) (M : Z.Modules)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Z)))
    (iso : uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj M.val ≅
      schemeEtaleZariskiModulePresheaf Z E) :
    (HodgeAtoms.SchemeEtaleZariski.nativeZariskiSheafLift Z).obj M ≅
      (Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Z)).obj E where
  hom :=
    ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom
          { toFun := fun x => iso.hom.app (AsSmall.equiv.inverse.op.obj U) x
            map_add' := fun x y =>
              (iso.hom.app (AsSmall.equiv.inverse.op.obj U)).hom.map_add x y
            map_zero' :=
              (iso.hom.app (AsSmall.equiv.inverse.op.obj U)).hom.map_zero }
        naturality := fun {U V} i => by
          ext x
          exact ConcreteCategory.congr_hom
            (iso.hom.naturality (AsSmall.equiv.inverse.op.map i)) x }
      (fun U s x => by
        cases s with
        | up s₀ =>
          exact (iso.hom.app (AsSmall.equiv.inverse.op.obj U)).hom.map_smul s₀ x)⟩
  inv :=
    ⟨PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom
          { toFun := fun x => iso.inv.app (AsSmall.equiv.inverse.op.obj U) x
            map_add' := fun x y =>
              (iso.inv.app (AsSmall.equiv.inverse.op.obj U)).hom.map_add x y
            map_zero' :=
              (iso.inv.app (AsSmall.equiv.inverse.op.obj U)).hom.map_zero }
        naturality := fun {U V} i => by
          ext x
          exact ConcreteCategory.congr_hom
            (iso.inv.naturality (AsSmall.equiv.inverse.op.map i)) x }
      (fun U s x => by
        cases s with
        | up s₀ =>
          exact (iso.inv.app (AsSmall.equiv.inverse.op.obj U)).hom.map_smul s₀ x)⟩
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let x' : (uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj M.val).obj
        (AsSmall.equiv.inverse.op.obj U) := x
    exact ConcreteCategory.congr_hom
      (congrArg (fun f => f.app (AsSmall.equiv.inverse.op.obj U)) iso.hom_inv_id) x'
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let x' : (schemeEtaleZariskiModulePresheaf Z E).obj
        (AsSmall.equiv.inverse.op.obj U) := x
    exact ConcreteCategory.congr_hom
      (congrArg (fun f => f.app (AsSmall.equiv.inverse.op.obj U)) iso.inv_hom_id) x'

set_option cleanup.letToHave false in
private theorem isIso_of_simple_section_spec
    {X Y : Scheme.{u}} (r : Y ⟶ X)
    (E_X : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (E_Y : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X E_X)
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y E_Y)
    (hK : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) E_X)
    (hL : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Y)) E_Y)
    (η : Sheaf.RingedToposMorphism (SmallRing X) (SmallRing Y))
    (t : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y))
      (Sheaf.RingedToposMorphism.comp
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X) η))
    (φ_et : (Sheaf.modulePullback (SmallRing X) (SmallRing Y) η).obj E_X ⟶ E_Y) [IsIso φ_et]
    (e : (Scheme.Modules.pullback r).obj A ⟶ B)
    (he_simple : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      let V := (Opens.map r.base).obj U
      let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
      let U' := op (opens.functor.obj U)
      let x₀ := a.hom.app (op U) (ULift.up x)
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := t.toGeometricIso.beta
      ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        b.inv.app (op V)
          ((commute.inv.app (TY.obj E_Y)).hom.app U'
            (((HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X).geometric.R.map
              (TX.map ((Sheaf.modulePullbackDirectImageAdjunction _ _ η).homEquiv E_X E_Y φ_et))).hom.app
              U' x₀))) :
    IsIso e := by
  have : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).counit.app E_X) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData X).2.1 E_X hK
  have : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y)).counit.app E_Y) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData Y).2.1 E_Y hL
  have hXqc := (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData X).2.2 E_X hK
  have hPullQc := HodgeAtoms.SchemeEtaleZariski.zariskiLiftedPullback_isQuasicoherent r hXqc
  have hYqc := (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData Y).2.2 E_Y hL
  have : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y)).unit.app
      ((Sheaf.modulePullback _ _
          (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)).obj
        ((Sheaf.moduleDirectImage
          (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).obj E_X))) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData Y).1 _ hPullQc
  have : IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y)).unit.app
      ((Sheaf.moduleDirectImage
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y)).obj E_Y)) :=
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiQcEquivalenceData Y).1 _ hYqc
  obtain ⟨ψ_Z, heZ, hψ_eval⟩ := ringedToposSquareTransport_exists_isIso
    (HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r)
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y)
    η t φ_et
  let aS := isoSheafLift X A E_X a
  let bS := isoSheafLift Y B E_Y b
  have hm_sec : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        bS.inv.val.app (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))
          (ψ_Z.val.app (op (AsSmall.equiv.functor.obj U))
            (aS.hom.val.app (op (AsSmall.equiv.functor.obj U)) (ULift.up x))) := by
    intro U x
    refine (he_simple U x).trans ?_
    change b.inv.app (op ((Opens.map r.base).obj U)) _ =
      b.inv.app (op ((Opens.map r.base).obj U))
        (ψ_Z.val.app (op (AsSmall.equiv.functor.obj U)) (a.hom.app (op U) (ULift.up x)))
    rw [hψ_eval (op (AsSmall.equiv.functor.obj U)) (a.hom.app (op U) (ULift.up x))]
  exact isIsoOfLiftedSectionEq r
    ((Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X)).obj E_X)
    ((Sheaf.moduleDirectImage
      (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y)).obj E_Y)
    A B aS bS ψ_Z heZ e hm_sec

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
private theorem flatSchemeDegreeZeroSectionSpec_to_simple
    {X Y : Scheme.{u}} (r : Y ⟶ X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X ((DerivedCategory.homologyFunctor _ 0).obj K))
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y ((DerivedCategory.homologyFunctor _ 0).obj L))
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
      let θ : ((DerivedCategory.homologyFunctor _ 0).obj (D.obj K)) ≅
          F.obj ((DerivedCategory.homologyFunctor _ 0).obj K) :=
        ((DerivedCategory.homologyFunctor _ 0).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫
            (DerivedCategory.homologyFunctor _ 0).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let rZ := HodgeAtoms.SchemeEtaleZariski.zariskiLiftedRingedToposMorphism.{u, u + 1} r
      let ηTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying η)
      let εXTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X))
      let εYTypes := eqToIso (Sheaf.moduleDirectImage_comp_underlying
        (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y))
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      let m := adj.homEquiv _ _ (θ.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ)
      ∀ (e : (Scheme.Modules.pullback r).obj A ⟶ B),
        (∀ (U : X.Opens) (x : A.val.obj (op U)),
          let V := (Opens.map r.base).obj U
          let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (opens.functor.obj U)
          let x₀ := a.hom.app (op U) (ULift.up x)
          let x₁ := (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X).geometric.R.map (TX.map m)
            |>.hom.app U' ((εXTypes.app ((DerivedCategory.homologyFunctor _ 0).obj K)).hom.hom.app U' x₀)
          let x₂ := (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X).geometric.R.map (ηTypes.hom.app ((DerivedCategory.homologyFunctor _ 0).obj L))
            |>.hom.app U' x₁
          let x₃ := (commute.inv.app (TY.obj ((DerivedCategory.homologyFunctor _ 0).obj L))).hom.app U' x₂
          let x₄ := rZ.geometric.R.map (εYTypes.inv.app ((DerivedCategory.homologyFunctor _ 0).obj L))
            |>.hom.app U' x₃
          ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
            b.inv.app (op V) x₄) →
        ∀ (U : X.Opens) (x : A.val.obj (op U)),
          let V := (Opens.map r.base).obj U
          let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (opens.functor.obj U)
          let x₀ := a.hom.app (op U) (ULift.up x)
          ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
            b.inv.app (op V)
              ((commute.inv.app (TY.obj ((DerivedCategory.homologyFunctor _ 0).obj L))).hom.app U'
                (((HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X).geometric.R.map
                  (TX.map m)).hom.app U' x₀)) := by
  intro hX hY η F D hLim hColim C k h θ adj rZ ηTypes εXTypes εYTypes TX TY commute m
  generalize m = m'
  clear m μ adj θ h k C hColim hLim D F
  intro e hspec U x
  refine (hspec U x).trans ?_
  refine congrArg _ ?_
  refine (eq_of_heq (map_eqToIso_inv_heq _ rZ.geometric.R _ _ _)).trans ?_
  refine congrArg _ ?_
  refine (eq_of_heq (map_eqToIso_hom_heq _
    (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X).geometric.R _ _ _)).trans ?_
  refine congrArg _ ?_
  exact eq_of_heq (sectionEqToIsoTransport _ _ _ _)

set_option cleanup.letToHave false in
private theorem flatSchemeDegreeZeroComparisonIsIso_of_simple
    {X Y : Scheme.{u}} (r : Y ⟶ X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X ((DerivedCategory.homologyFunctor _ 0).obj K))
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y ((DerivedCategory.homologyFunctor _ 0).obj L))
    (hK : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((DerivedCategory.homologyFunctor _ 0).obj K))
    (hL : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Y))
      ((DerivedCategory.homologyFunctor _ 0).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    [IsIso μ] :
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
      let θ : ((DerivedCategory.homologyFunctor _ 0).obj (D.obj K)) ≅
          F.obj ((DerivedCategory.homologyFunctor _ 0).obj K) :=
        ((DerivedCategory.homologyFunctor _ 0).mapIso (D.mapIso k)).symm ≪≫ h.choose ≪≫
          F.mapIso (((DerivedCategory.homologyFunctorFactors
            (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) 0).app C).symm ≪≫
            (DerivedCategory.homologyFunctor _ 0).mapIso k)
      let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ η
      let TX := SheafOfModules.toSheaf (ringCatSheaf (SmallRing X)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let TY := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Y)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let commute := (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
      let m := adj.homEquiv _ _ (θ.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ)
      ∀ (e : (Scheme.Modules.pullback r).obj A ⟶ B),
        (∀ (U : X.Opens) (x : A.val.obj (op U)),
          let V := (Opens.map r.base).obj U
          let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
          let U' := op (opens.functor.obj U)
          let x₀ := a.hom.app (op U) (ULift.up x)
          ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
            b.inv.app (op V)
              ((commute.inv.app (TY.obj ((DerivedCategory.homologyFunctor _ 0).obj L))).hom.app U'
                (((HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism X).geometric.R.map
                  (TX.map m)).hom.app U' x₀))) →
        IsIso e := by
  intro hX hY η F D hLim hColim C k h θ adj TX TY commute m e he_simple
  have : IsIso (θ.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ) := by infer_instance
  exact isIso_of_simple_section_spec r
    ((DerivedCategory.homologyFunctor _ 0).obj K)
    ((DerivedCategory.homologyFunctor _ 0).obj L)
    A B a b hK hL η
    (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiRingedSquare r).choose
    (θ.inv ≫ (DerivedCategory.homologyFunctor _ 0).map μ) e he_simple

set_option cleanup.letToHave false in
/-- When `μ : Lr^* K ⟶ L` is an isomorphism between small étale complexes with quasi-coherent
degree-zero cohomology, the Zariski degree-zero comparison morphism produced by
`flatSchemeDegreeZeroComparison` is an isomorphism. -/
@[blueprint "smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso"]
theorem flatSchemeDegreeZeroComparisonIsIso
    {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val ≅
      schemeEtaleZariskiModulePresheaf X ((DerivedCategory.homologyFunctor _ 0).obj K))
    (b : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Y ((DerivedCategory.homologyFunctor _ 0).obj L))
    (hK : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((DerivedCategory.homologyFunctor _ 0).obj K))
    (hL : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing Y))
      ((DerivedCategory.homologyFunctor _ 0).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    [IsIso μ] :
    IsIso (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose) :=
  flatSchemeDegreeZeroComparisonIsIso_of_simple r K L A B a b hK hL μ
    (flatSchemeDegreeZeroComparison r K L A B a b).choose
    (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
    ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose
    (flatSchemeDegreeZeroSectionSpec_to_simple r K L A B a b μ
      (flatSchemeDegreeZeroComparison r K L A B a b).choose
      (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
      ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose
      ((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose_spec)

end HodgeAtoms.Stack
