module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.condition_raw

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X
set_option quotPrecheck false in
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

section Sections

set_option backward.isDefEq.respectTransparency false in
/-- The section equation of the degree-zero map condition, with a named mate, is equivalent
to the same equation without the identifications of the underlying sheaves of direct images. -/
private theorem rawSection_mate_iff {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L)) :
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
      ∀ μ : D.obj K ⟶ L,
        let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
        ∀ m', m' = m →
        ∀ e : (Scheme.Modules.pullback r).obj A ⟶ B,
          (∀ (U : X.Opens) (x : A.val.obj (op U)),
            let V := (Opens.map r.base).obj U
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
              b.inv.app (op V) x₄) ↔
          ∀ (U : X.Opens) (x : A.val.obj (op U)),
            let V := (Opens.map r.base).obj U
            let opens : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
            let U' := op (opens.functor.obj U)
            let x₀ := a.hom.app (op U) (ULift.up x)
            ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
              b.inv.app (op V) ((commute.inv.app (TY.obj ((H₀).obj L))).hom.app U'
                (((ε X).geometric.R.map (TX.map m')).hom.app U' x₀)) := by
  refine fun hLim hColim μ m' hm => ?_
  subst hm
  exact rawSection_iff r K L A B a b hLim hColim μ

set_option backward.isDefEq.respectTransparency false in
/-- A module map satisfying the long section equation of the degree-zero map condition
satisfies the short one, written with `mateSection` and `degreeZeroMate`. -/
private theorem sections_of_raw {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L)) :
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
      ∀ μ : D.obj K ⟶ L,
        let m := adj.homEquiv _ _ (θ.inv ≫ (H₀).map μ)
        ∀ e : (Scheme.Modules.pullback r).obj A ⟶ B,
          (∀ (U : X.Opens) (x : A.val.obj (op U)),
            let V := (Opens.map r.base).obj U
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
              b.inv.app (op V) x₄) →
          ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U))
          (mateSection r (degreeZeroMate r K L μ) U (a.hom.app (op U) (ULift.up x))) := by
  refine fun hLim hColim μ e h => ?_
  have h' := (rawSection_mate_iff r K L A B a b hLim hColim μ (degreeZeroMate r K L μ)
    (conditionMate_let_eq r K L μ).symm e).1 h
  intro U x
  rw [mateSection_def]
  exact h' U x

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The module map chosen by `flatSchemeDegreeZeroComparison` satisfies the short section
equation written with `mateSection` and `degreeZeroMate`. -/
theorem chosen_sections {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r) (DM X) (DM Y)).obj K ⟶ L)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing X) (SmallRing Y)
      (inducedEtaleRingedToposMorphism (schemeStackMap r) (DM X) (DM Y)))]
    : ∀ (U : X.Opens) (x : A.val.obj (op U)),
      ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose)).app U x) =
        b.inv.app (op ((Opens.map r.base).obj U))
          (mateSection r (degreeZeroMate r K L μ) U (a.hom.app (op U) (ULift.up x))) := 
  sections_of_raw r K L A B a b (flatSchemeDegreeZeroComparison r K L A B a b).choose (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose μ
    (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose)
    (((flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose_spec μ).exists.choose_spec)

end Sections

end HodgeAtoms.Stack
