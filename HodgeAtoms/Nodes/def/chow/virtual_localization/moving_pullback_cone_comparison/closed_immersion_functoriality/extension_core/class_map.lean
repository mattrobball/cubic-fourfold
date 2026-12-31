module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.class_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_semiinvariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

theorem coneSpecialization_classMap {W M D : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hM : IsDeligneMumford M) (hD : IsDeligneMumford D)
    (w : StackInGroupoids.Hom W M) (u : StackInGroupoids.Hom D W)
    (V : AlgebraicSpaceEtaleObject W.toSchPseudofunctor)
    (O : AlgebraicSpaceEtaleObject D.toSchPseudofunctor)
    (pt : (sectionPairPresheaf u V hW hD).obj (op O)) :
    let gu := inducedEtaleRingedToposMorphism u hW hD
    let φ := (inducedEtaleRingedToposMorphism w hM hW).structureMap
    let Q := cotangentKernelInQuotientRing.{1} φ
    let C := dmConormalModule w hM hW
    let P := Sheaf.modulePullback.{1} _ _ gu
    ∀ (N : DifferentialStackModules D) (cb : P.obj Q ⟶ N)
      (s : (cotangentKernelInSourceRing.{1} φ).val.obj (op V)),
      (P.map (eqToHom (dmConormalModule_def w hM hW)) ≫ cb).val.app (op O)
        (etaleSectionPullbackPub u hW hD C V O pt (dmConormalClass w hM hW V s)) =
          cb.val.app (op O) (modulePullbackPointValue gu Q (dmSectionPairPoint u hW hD pt)
            (cotangentKernelSectionClass φ s)) := by
  intro gu φ Q C P N cb s
  let x := dmConormalClass w hM hW V s
  let p := dmSectionPairPoint u hW hD pt
  have he : etaleSectionPullbackPub u hW hD C V O pt x = modulePullbackPointValue gu C p x :=
    (etaleSectionPullbackPub_eq_pointValue u hW hD C V O pt x).trans
      (congrArg (fun z => modulePullbackPointValue gu C z x)
        (dmSectionPairPoint_eq_sectionPairs u hW hD pt).symm)
  let a := eqToHom (dmConormalModule_def w hM hW)
  exact congrArg (cb.val.app (op O))
    ((congrArg ((P.map a).val.app (op O)) he).trans
      ((modulePullbackPointValue_naturality gu a p x).trans
        (congrArg (modulePullbackPointValue gu Q p) (coneSpecialization_classValue w hM hW V s).2)))
end HodgeAtoms.Stack
