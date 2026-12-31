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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.dual_frame_evaluation.dual_frame_evaluation_under_comparison

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- On a scheme, every frame of a finite locally free sheaf induces a dual frame of its
internal dual; the frame sections pair by the Kronecker delta under evaluation. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.dual_frame_evaluation"]
theorem determinant_dual_frame_evaluation
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) (U : Y.Opens)
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ F.over U) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    ∃ eDual : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
        Fdual.over U,
      ∀ (j k : Fin r),
        letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
          TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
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
        else 0 := by
  have hcmp := _root_.restriction_internal_hom_isomorphism
    Y U F (SheafOfModules.unit Y.ringCatSheaf)
  exact HodgeAtoms.dual_frame_evaluation_under_comparison Y r F U e hcmp

end HodgeAtoms
