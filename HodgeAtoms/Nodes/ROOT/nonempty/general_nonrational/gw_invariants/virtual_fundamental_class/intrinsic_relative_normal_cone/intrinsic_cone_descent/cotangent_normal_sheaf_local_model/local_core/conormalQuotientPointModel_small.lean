module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreSize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A quotient comparison respecting the projection to a faithful system of tests
transports the geometric size bound to the associated abelian quotient. -/
theorem conormalQuotientPointModel_small {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) (hH : Scheme.Modules.isFiniteLocallyFree U H.obj)
    {D : Type 1} [Category.{1} D] {J : GrothendieckTopology D}
    (f : Arrow (Sheaf J AddCommGrpCat.{1})) (T : D ⥤ Over U) [T.Faithful]
    (e : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack J f.left f.right f.hom).CoGrothendieck)
    (m : conormalQuotientPointModel d f T e.functor) (W : D) :
    EssentiallySmall.{0} ((abelianQuotientStack J f.left f.right f.hom).obj ⟨op W⟩) := by
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  let A := relativeSpecSymmetricAlgebraAddGrp U
  let Q := quotientSlice (A.obj (op H)).X (A.obj (op E)).X
  have : (conormalQuotientTotal d).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence Q
  have : EssentiallySmall.{0} (Q.obj ⟨op (T.obj W)⟩) :=
    conormalQuotient_fiber_small d hH (T.obj W)
  exact essentiallySmall_of_total_comparison (abelianQuotientStack J f.left f.right f.hom) Q
    (conormalQuotientTotal d) e.functor T m.base W

end CotangentLocal
end HodgeAtoms.Stack
