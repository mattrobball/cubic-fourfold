module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QuasiCoherentPullback
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The derived equivalence between modules on the lifted Zariski site of a scheme and modules
on the universe-lifted scheme. -/
def zariskiULiftDerivedEquiv (T : Scheme.{u})
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))] :
    DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ≌
      DerivedCategory (schemeULift T).Modules :=
  (schemeULiftModuleEquiv T).mapDerivedCategory

variable {X S : Scheme.{u}} (f : X ⟶ S)
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
    (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]

/-- The comparison of derived pullbacks, read on flat-term K-flat complexes. -/
private def zariskiULiftPullbackFlatIso :
    let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    data.functor ⋙ (schemeULiftModuleEquiv S).functor.mapDerivedCategory ⋙
        Stacks.Duality.derivedPullback (schemeULiftMap f) ≅
      data.functor ⋙ CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f) ⋙
        (schemeULiftModuleEquiv X).functor.mapDerivedCategory := by
  intro data
  let RS := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let RX := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
  let g := schemeULiftMap f
  let AS := SheafOfModules.{u + 1} (ringCatSheaf RS)
  let AX := SheafOfModules.{u + 1} (ringCatSheaf RX)
  let eS := schemeULiftModuleEquiv S
  let eX := schemeULiftModuleEquiv X
  let P := (HodgeAtoms.SchemeFlatCochain.sourceData RS).flatKFlat
  let qS := HomotopyCategory.quotient AS (ComplexShape.up ℤ)
  let qX := HomotopyCategory.quotient AX (ComplexShape.up ℤ)
  letI : (CategoryTheory.Sheaf.modulePullback RS RX φ).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso RS RX φ).choose
  let s1 := Functor.isoWhiskerLeft (P.ι ⋙ qS)
    (Functor.isoWhiskerRight eS.functor.mapDerivedCategoryFactorsh
      (Stacks.Duality.derivedPullback g))
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  let γ := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
    g.toLRSHom.toShHom
  have hγ : ∀ K : P.FullSubcategory,
      IsIso (γ.app ((P.ι ⋙ qS ⋙ eS.functor.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) := by
    intro K
    exact Stacks.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
      g.toLRSHom.toShHom _
      (kFlatComplex_schemeULiftModuleEquiv K.obj K.property.1 K.property.2)
  let s2 := NatIso.ofComponents
    (F := P.ι ⋙ qS ⋙ eS.functor.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      (DerivedCategory.Qh ⋙ Stacks.Duality.derivedPullback g))
    (G := P.ι ⋙ qS ⋙ eS.functor.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      ((AlgebraicGeometry.Scheme.Modules.pullback g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh))
    (fun K => haveI := hγ K; asIso (γ.app
      ((P.ι ⋙ qS ⋙ eS.functor.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)))
    (fun h => γ.naturality _)
  letI : (Stacks.RingedSpaceModuleAdjunction.modulePullback
      g.toLRSHom.toShHom).PreservesZeroMorphisms :=
    inferInstanceAs ((AlgebraicGeometry.Scheme.Modules.pullback g).PreservesZeroMorphisms)
  let s3 := Functor.isoWhiskerLeft P.ι
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (schemeULiftPullbackIso f) (ComplexShape.up ℤ))
      (HomotopyCategory.quotient (schemeULift X).Modules (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh))
  let s4 := (Functor.isoWhiskerLeft
    (P.ι ⋙ (CategoryTheory.Sheaf.modulePullback RS RX φ).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ qX) eX.functor.mapDerivedCategoryFactorsh).symm
  have := CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparisonIsIso RS RX φ
  let s5 := Functor.isoWhiskerRight
    (asIso (CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison RS RX φ)).symm
    eX.functor.mapDerivedCategory
  exact s1 ≪≫ s2 ≪≫ s3 ≪≫ s4 ≪≫ s5

/-- Derived pullback along a morphism of schemes agrees, under `zariskiULiftDerivedEquiv`, with
the derived pullback of the lifted Zariski ringed topoi. -/
def zariskiULiftPullbackIso :
    (schemeULiftModuleEquiv S).functor.mapDerivedCategory ⋙ Stacks.Duality.derivedPullback (schemeULiftMap f) ≅
      CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f) ⋙
        (schemeULiftModuleEquiv X).functor.mapDerivedCategory :=
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1}
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  haveI : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  Localization.liftNatIso data.functor data.weakEquivalences _ _ _ _
    (zariskiULiftPullbackFlatIso f)

/-- The value of `zariskiULiftPullbackIso` on a flat-term K-flat complex `K`: both derived
pullbacks are computed by the degreewise pullback of `K`. -/
theorem zariskiULiftPullbackIso_hom_app
    (K : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hK : K.IsKFlat)
    (hF : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (K.X n)) :
    let RS := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    let RX := (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    let φ := zariskiLiftedRingedToposMorphism.{u, u + 1} f
    let g := schemeULiftMap f
    letI : (CategoryTheory.Sheaf.modulePullback RS RX φ).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso RS RX φ).choose
    letI : (Stacks.RingedSpaceModuleAdjunction.modulePullback
        g.toLRSHom.toShHom).PreservesZeroMorphisms :=
      inferInstanceAs ((AlgebraicGeometry.Scheme.Modules.pullback g).PreservesZeroMorphisms)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
    letI : HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
    (zariskiULiftPullbackIso f).hom.app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategory.map
          ((CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison RS RX φ).app
            ⟨K, hK, hF⟩) =
      (Stacks.Duality.derivedPullback g).map
          ((schemeULiftModuleEquiv S).functor.mapDerivedCategoryFactorsh.hom.app
            ((HomotopyCategory.quotient _ _).obj K)) ≫
        (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
          g.toLRSHom.toShHom).app
            (((schemeULiftModuleEquiv S).functor.mapHomotopyCategory (ComplexShape.up ℤ)).obj
              ((HomotopyCategory.quotient _ _).obj K)) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
          ((NatIso.mapHomologicalComplex (schemeULiftPullbackIso f)
            (ComplexShape.up ℤ)).hom.app K)) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient _ _).obj
            (((CategoryTheory.Sheaf.modulePullback RS RX φ).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K)) := by
  intro RS RX φ g
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1} RS
  haveI : data.functor.IsLocalization data.weakEquivalences := data.isLocalization
  have h : (zariskiULiftPullbackIso f).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) =
      (zariskiULiftPullbackFlatIso f).hom.app ⟨K, hK, hF⟩ :=
    (Localization.liftNatTrans_app data.functor data.weakEquivalences _ _ _ _
      (zariskiULiftPullbackFlatIso f).hom ⟨K, hK, hF⟩).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  rw [h]
  have := CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparisonIsIso RS RX φ
  simp only [zariskiULiftPullbackFlatIso, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  dsimp only [Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatIso.ofComponents_hom_app, asIso_hom, Iso.symm_hom]
  have hc := ((schemeULiftModuleEquiv X).functor.mapDerivedCategory.mapIso
    ((asIso (CategoryTheory.Sheaf.totalLeftPullbackFlatKFlatComparison RS RX φ)).app
      ⟨K, hK, hF⟩)).inv_hom_id
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) hc).trans (Category.comp_id _))))

end HodgeAtoms.SchemeEtaleZariski
