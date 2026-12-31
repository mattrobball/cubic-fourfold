module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- The small étale realization of the dual of a finite locally free sheaf is the dual of
its small étale realization. -/
theorem bigJFixed_dual_realization (D : Scheme.{0}) (V : FiniteLocallyFreeSheaf D) :
    Nonempty ((normalChartEtaleModule D).obj (SheafOfModules.dual (R := D.sheaf) V.obj) ≅
      ((normalChartEtaleModule D).obj V.obj).dual) := by
  letI := NativeZariskiLiftAssembly.nativeZariskiModuleLiftMonoidal (T := D)
  letI := Sheaf.modulePullbackMonoidal.{1} _ _ (etaleZariskiRingedToposMorphism D)
  have hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf D.sheaf) V.obj := V.property
  haveI : IsIso (TauCeti.dualTensorIhom V.obj) :=
    isIso_dualTensorIhom_of_isFiniteLocallyFree (R := D.sheaf) V.obj hV
  haveI : ExactPairing ((ihom V.obj).obj (MonoidalCategoryStruct.tensorUnit D.Modules)) V.obj :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  have hiso : IsIso (monoidalInternalDualComparison (normalChartEtaleModule D) V.obj) :=
    monoidalInternalDualComparison_isIso (normalChartEtaleModule D) V.obj
      ((ihom V.obj).obj (MonoidalCategoryStruct.tensorUnit D.Modules))
  exact ⟨@asIso _ _ _ _ (monoidalInternalDualComparison (normalChartEtaleModule D) V.obj) hiso⟩

end HodgeAtoms
