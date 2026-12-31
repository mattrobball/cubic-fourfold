module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free.restriction_internal_hom_isomorphism
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.compatible_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.presheaf_determinant_pairing_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.determinant_dual_pairing_sheafification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.presheaf_eval_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.local_evaluation_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.sheafified_determinant_frame_value

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing"]
theorem determinant_dual_evaluation_pairing
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    let D := ((SheafOfModules.exteriorPower Y.sheaf r).obj F)
    let Ddual := ((SheafOfModules.exteriorPower Y.sheaf r).obj Fdual)
    ∃ ev : D ⊗ Ddual ⟶ SheafOfModules.unit Y.ringCatSheaf,
      let evSheafified := ((SheafOfModules.exteriorPowerIso (R := Y.sheaf) r F).inv ⊗ₘ
        (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r Fdual).inv) ≫ ev
      ∀ (U : Y.Opens)
        (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ F.over U)
        (eDual : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
          Fdual.over U),
        letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
          TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
        (∀ (j k : Fin r),
          (SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j) ⊗ₘ
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)) ≫
            (eDual.hom ⊗ₘ e.hom) ≫ (Fdual.overTensorIso F U).inv ≫
            (SheafOfModules.overFunctor Y.ringCatSheaf U).map
              ((β_ Fdual F).hom ≫
                ((ihom.adjunction F).homEquiv Fdual
                  (SheafOfModules.unit Y.ringCatSheaf)).symm (𝟙 Fdual)) ≫
            (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom =
          if j = k then
            (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).hom
          else 0) →
        let θF := Classical.choose
          ((HodgeAtoms.determinant_line_bundle_invertible Y r F).1 U e)
        let θFdual := Classical.choose
          ((HodgeAtoms.determinant_line_bundle_invertible Y r Fdual).1 U eDual)
        (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv ≫
            (θFdual.hom ⊗ₘ θF.hom) ≫
            (SheafOfModules.overTensorIso _ _ U).inv ≫
            (SheafOfModules.overFunctor Y.ringCatSheaf U).map ((β_ _ _).hom ≫ evSheafified) ≫
            (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom =
          𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) := by
  classical
  letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalClosed Y.sheaf
  letI : MonoidalCategory Y.Modules :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : MonoidalClosed Y.Modules :=
    TauCeti.SheafOfModules.monoidalClosed Y.sheaf
  let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
  let ev := determinantDualCanonicalEvaluation Y r F
  refine ⟨ev, ?_⟩
  intro evSheafified U e eDual hframe
  intro θF θFdual
  classical
  letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
  have hMatrix :
      ∀ (W : Over U) (j k : Fin r),
        (determinantDualPresheafEvaluation Y F).app' (.op W.left)
          (((eDual.hom.val.app (.op W))
            ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
              (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))) ⊗ₜ
            ((e.hom.val.app (.op W))
            ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)).val.app
              (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))))) =
          if j = k then (1 : Y.sheaf.obj.obj (.op W.left)) else 0 := by
    intro W j k
    rw [determinant_dual_presheaf_eval_bridge Y r F U e eDual W j k]
    exact determinant_dual_evaluation_local_matrix (Y.sheaf.over U) r _ _ _ eDual e
      hframe W j k
  have hθF := (Classical.choose_spec
    ((HodgeAtoms.determinant_line_bundle_invertible Y r F).1 U e)).1
  have hθFdual := (Classical.choose_spec
    ((HodgeAtoms.determinant_line_bundle_invertible Y r Fdual).1 U eDual)).1
  exact determinant_dual_evaluation_sheafified_frame_value Y r F U e eDual
    hMatrix hθF hθFdual

end HodgeAtoms
