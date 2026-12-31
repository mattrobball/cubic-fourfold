module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_q
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_key
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_flat_pullback_delta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_tensor_compat_formulas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_tensor_compat_flat

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Prod

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open Stacks.Cohomology.DerivedPullbackTensor in
attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal
  abelianStructureSheafRing

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The comparison of derived pullbacks on the Zariski sites and on the universe-lifted schemes
is compatible with the two derived tensor comparisons. -/
theorem zariskiULiftPullbackIso_tensor {X S : Scheme.{u}} (f : X ⟶ S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]
    (P Q : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))) :
    letI := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
    letI := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
    letI : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Monoidal :=
      (CategoryTheory.Sheaf.pullback_symmetric_monoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).toMonoidal
    (zariskiULiftPullbackIso f).hom.app (P ⊗ Q) ≫
        (schemeULiftModuleEquiv X).functor.mapDerivedCategory.map
          (Functor.OplaxMonoidal.δ (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) P Q) =
      (Stacks.Duality.derivedPullback (schemeULiftMap f)).map
          ((zariskiULiftTensorIso S).inv.app (P, Q)) ≫
        (Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)).app
          ((schemeULiftModuleEquiv S).functor.mapDerivedCategory.obj P,
            (schemeULiftModuleEquiv S).functor.mapDerivedCategory.obj Q) ≫
        ((zariskiULiftPullbackIso f).hom.app P ⊗ₘ (zariskiULiftPullbackIso f).hom.app Q) ≫
        (zariskiULiftTensorIso X).hom.app
          ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj P, (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj Q) := by
  let _ := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let _ := _root_.derived_monoidal_structure.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift S)
  let _ := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift X)
  let _ : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Monoidal :=
    (CategoryTheory.Sheaf.pullback_symmetric_monoidal (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).toMonoidal
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift S).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift S).sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift S)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift X).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (Stacks.SheafOfModules.Tensor.ringSheaf (schemeULift X).sheaf)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift X)
  let PcS := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).flatKFlat
  let PcX := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).flatKFlat
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} S).1).monoidal
  let _ := (HodgeAtoms.SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).monoidal
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let _ : PcX.IsMonoidal := flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let qS : PcS.FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) :=
    PcS.ι ⋙ DerivedCategory.Q
  let qX : PcX.FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :=
    PcX.ι ⋙ DerivedCategory.Q
  let _ : qS.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let _ : qX.Monoidal := _root_.HodgeAtoms.SchemeFlatCochain.quotientMonoidal.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
  let F := CategoryTheory.Sheaf.flatKFlatCochainPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let _ : F.Monoidal := CategoryTheory.Sheaf.flatKFlatCochainPullbackMonoidal
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
  let data := HodgeAtoms.SchemeFlatCochain.localizationData.{u + 1, u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
  let eQ : data.functor ≅ qS :=
    Functor.isoWhiskerLeft PcS.ι (DerivedCategory.quotientCompQhIso _)
  let W := (HomologicalComplex.quasiIso
    (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) (ComplexShape.up ℤ)).inverseImage PcS.ι
  have : data.functor.IsLocalization W := data.isLocalization
  have : qS.IsLocalization W := Functor.IsLocalization.of_iso W eQ
  let _ : (Stacks.RingedSpaceModuleAdjunction.modulePullback
      (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
    inferInstanceAs
      ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap f)).PreservesZeroMorphisms)
  let _ : (CategoryTheory.Sheaf.modulePullback
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  let c := zariskiULiftPullbackIso f
  let L := (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
  let gs := Stacks.Duality.derivedPullback (schemeULiftMap f)
  let i := (schemeULiftModuleEquiv S).functor.mapDerivedCategory
  let j := (schemeULiftModuleEquiv X).functor.mapDerivedCategory
  let τ := Stacks.Duality.ProjectionFormulaMonoidal.tensorComparison (schemeULiftMap f)
  let τ₁ : tensor (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))) ⋙ i ⋙ gs ⟶
      L.prod L ⋙ tensor (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))) ⋙ j :=
    Functor.whiskerLeft (tensor _) c.hom ≫
      Functor.whiskerRight (Functor.Monoidal.μNatIso L).inv j
  let τ₂ : tensor (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))) ⋙ i ⋙ gs ⟶
      L.prod L ⋙ tensor (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))) ⋙ j :=
    Functor.whiskerRight (zariskiULiftTensorIso S).inv gs ≫
      Functor.whiskerLeft (i.prod i) τ ≫
      Functor.whiskerRight (NatTrans.prod c.hom c.hom) (tensor _) ≫
      Functor.whiskerLeft (L.prod L) (zariskiULiftTensorIso X).hom
  have hτ : τ₁ = τ₂ := by
    refine Localization.natTrans_ext (qS.prod qS) (W.prod W) fun z => ?_
    obtain ⟨x, y⟩ := z
    exact zariskiULiftPullbackIso_tensor_flatKFlat f x y
  exact congr_app hτ (P, Q)

end HodgeAtoms.SchemeEtaleZariski

end
