module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- `restrictEtaleCohomologyToSchemeCharts` is additive. -/
theorem restrictEtaleCohomologyToSchemeCharts_add
    (X : AlgSpace.{u}) (F : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) (n : ℕ)
    (x y :
      letI : HasExt.{u + 1} (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
      Sheaf.H F n) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    restrictEtaleCohomologyToSchemeCharts X F n (x + y) =
      restrictEtaleCohomologyToSchemeCharts X F n x +
        restrictEtaleCohomologyToSchemeCharts X F n y := by
  dsimp only [restrictEtaleCohomologyToSchemeCharts]
  exact map_add _ x y

/-- `dmCohomGroupToSchemeCharts` is additive. -/
theorem dmCohomGroupToSchemeCharts_add
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (n : ℕ)
    (x y : dmCohomGroup hY hT hP f π A J n) :
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    dmCohomGroupToSchemeCharts hY hT hP f π X v A J n (x + y) =
      dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x +
        dmCohomGroupToSchemeCharts hY hT hP f π X v A J n y := by
  dsimp only [dmCohomGroupToSchemeCharts]
  let hX := algebraicSpace_isDeligneMumford X
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let t := inducedEtaleRingedToposMorphism v hP hX
  obtain ⟨hCommShift, hTri⟩ := (Sheaf.ringedToposTotalLeftPullback_structures RP RX t).1
  let _ : (dmStackDerivedPullback v hP hX).CommShift ℤ := hCommShift
  let _ : (dmStackDerivedPullback v hP hX).IsTriangulated := hTri
  let _ : (dmStackDerivedPullback v hP hX).Additive := inferInstance
  let x' : 𝟙_ (DerivedCategory (DifferentialStackModules P)) ⟶
      (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).obj
        (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) := x
  let y' : 𝟙_ (DerivedCategory (DifferentialStackModules P)) ⟶
      (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).obj
        (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) := y
  have hMapAdd :
      (dmStackDerivedPullback v hP hX).map (x' + y') =
        (dmStackDerivedPullback v hP hX).map x' + (dmStackDerivedPullback v hP hX).map y' :=
    Functor.map_add _
  have hadd :
      (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map (x' + y') ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) =
        ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map x' ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J)) +
        ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map y' ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J)) := by
    rw [hMapAdd]
    simp only [Preadditive.comp_add, Preadditive.add_comp]
  change restrictEtaleCohomologyToSchemeCharts X _ n
      (moduleSheafCohomologyComparison (ringCatSheaf RX) _ n
        ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map (x' + y') ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J))) = _
  rw [hadd, moduleSheafCohomologyComparison_add, restrictEtaleCohomologyToSchemeCharts_add]

/-- `restrictEtaleCohomologyToSchemeCharts` is natural in the abelian sheaf. -/
theorem restrictEtaleCohomologyToSchemeCharts_natural
    (X : AlgSpace.{u}) {F₁ F₂ : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}} (f : F₁ ⟶ F₂) (n : ℕ)
    (x :
      letI : HasExt.{u + 1} (Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
      Sheaf.H F₁ n) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let J := schemeObjectSite S
    let K := etaleTopology S
    let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    letI : HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    restrictEtaleCohomologyToSchemeCharts X F₂ n (Sheaf.H.map f n x) =
      Sheaf.H.map (G.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K |>.map f) n
        (restrictEtaleCohomologyToSchemeCharts X F₁ n x) := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let J := schemeObjectSite S
  let K := etaleTopology S
  let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData S => Q.object)
  letI := schemeChartsDense X
  let A := AddCommGrpCat.{u + 1}
  let R : Sheaf K A ⥤ Sheaf J A := G.sheafPushforwardContinuous A J K
  let Z : A := .of (ULift.{u + 1} ℤ)
  let κ : (constantSheaf J A).obj Z ≅ R.obj ((constantSheaf K A).obj Z) :=
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).app
      ((Functor.const _).obj Z)
  change ⇑(Sheaf.H.pullback R κ.hom F₂ n) (Sheaf.H.map f n x) =
    Sheaf.H.map (R.map f) n (⇑(Sheaf.H.pullback R κ.hom F₁ n) x)
  exact Sheaf.H.pullback_naturality (pb := R) (c := κ.hom) f x

/-- `dmCohomGroupToSchemeCharts` is natural in the coefficient `J`. -/
theorem dmCohomGroupToSchemeCharts_naturality
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) {J J' : DifferentialStackModules T} (α : J ⟶ J') (n : ℕ)
    (z : dmCohomGroup hY hT hP f π A J n) :
    letI := schemeChartsDense X
    letI : HasExt.{u + 1} (Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    dmCohomGroupToSchemeCharts hY hT hP f π X v A J' n
        (z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).map
          (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
            (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
              (structureSheafCommRing P.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism π hT hP)).map α)) =
      Sheaf.H.map (((inducedFunctor
          (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
            Q.object)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
          (etaleTopology (ofAlgSpace X).toSchPseudofunctor)).map
        ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor))).map
          ((modulePullback (structureSheafCommRing P.toSchPseudofunctor)
              (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism v hP (algebraicSpace_isDeligneMumford X))).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α)))) n
        (dmCohomGroupToSchemeCharts hY hT hP f π X v A J n z) := by
  dsimp only [dmCohomGroupToSchemeCharts]
  let hX := algebraicSpace_isDeligneMumford X
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let t := inducedEtaleRingedToposMorphism v hP hX
  obtain ⟨hCommShift, hTri⟩ := (Sheaf.ringedToposTotalLeftPullback_structures RP RX t).1
  let _ : (dmStackDerivedPullback v hP hX).CommShift ℤ := hCommShift
  let _ : (dmStackDerivedPullback v hP hX).IsTriangulated := hTri
  let _ : (dmStackDerivedPullback v hP hX).Additive := inferInstance
  have hβ :
      (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map
            (z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).map
              (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
                (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                  (structureSheafCommRing P.toSchPseudofunctor)
                  (inducedEtaleRingedToposMorphism π hT hP)).map α)) ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J') =
        ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map z ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J)) ≫
        (DerivedCategory.singleFunctor _ (-(n : ℤ))).map
          ((modulePullback RP RX t).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α)) := by
    have hnat := ringedToposSinglePullbackComparison_naturality t (-(n : ℤ))
      (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
        (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism π hT hP)).map α)
    have hnat' : (Sheaf.ringedToposTotalLeftPullback RP RX t).map
          ((DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α)) ≫
        ringedToposSinglePullbackComparison t (-(n : ℤ))
          (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J') =
      ringedToposSinglePullbackComparison t (-(n : ℤ))
          (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) ≫
        (DerivedCategory.singleFunctor _ (-(n : ℤ))).map
          ((modulePullback RP RX t).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α)) := hnat
    show (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (Sheaf.ringedToposTotalLeftPullback RP RX t).map
            (z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).map
              (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
                (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                  (structureSheafCommRing P.toSchPseudofunctor)
                  (inducedEtaleRingedToposMorphism π hT hP)).map α)) ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J') =
        ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (Sheaf.ringedToposTotalLeftPullback RP RX t).map z ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J)) ≫
        (DerivedCategory.singleFunctor _ (-(n : ℤ))).map
          ((modulePullback RP RX t).map
            (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
              (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                (structureSheafCommRing P.toSchPseudofunctor)
                (inducedEtaleRingedToposMorphism π hT hP)).map α))
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [hnat']
  change restrictEtaleCohomologyToSchemeCharts X _ n
      (moduleSheafCohomologyComparison (ringCatSheaf RX) _ n
        ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
          (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε ≫
          (dmStackDerivedPullback v hP hX).map
            (z ≫ (DerivedCategory.singleFunctor (DifferentialStackModules P) (-(n : ℤ))).map
              (𝟙 (dmModulePullbackObj hY hP f A) ⊗ₘ
                (modulePullback (structureSheafCommRing T.toSchPseudofunctor)
                  (structureSheafCommRing P.toSchPseudofunctor)
                  (inducedEtaleRingedToposMorphism π hT hP)).map α)) ≫
          ringedToposSinglePullbackComparison t (-(n : ℤ))
            (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J'))) = _
  rw [hβ, moduleSheafCohomologyComparison_naturality,
    restrictEtaleCohomologyToSchemeCharts_natural]
  rfl

end HodgeAtoms.Stack
