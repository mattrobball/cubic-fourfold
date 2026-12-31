module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_coefficient
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A normalized pullback compares on every section pair with restriction
along the chart morphism defined by the pair. -/
theorem chartOver_restrict {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let U := ofAlgSpace Z.V
    let hU := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let T := structureSheafCommRing U.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism Z.v hX hU
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (ordinary : Sheaf.modulePullback R T η ≅ res), normalChartModulePullbackComparison hX Z ordinary →
      ∀ (M : SheafOfModules.{1} (ringCatSheaf R))
        (A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Q : AlgebraicSpaceEtaleObject U.toSchPseudofunctor)
        (s : (sectionPairPresheaf Z.v A hX hU).obj (op Q)) (x : M.val.obj (op A)),
      let f : ((sliceChartFunctor hX Z).obj Q).left ⟶ A := ⟨s.1, s.2.symm⟩
      (ordinary.hom.app M).val.app (op Q) (etaleSectionPullbackPub Z.v hX hU M A Q s x) =
        M.val.map f.op x := by
  intro U hU R T η res ordinary ho M A Q s x f
  refine (etaleSection_mateOnTypes Z.v hX hU M (res.obj M) (ordinary.hom.app M) A Q s x).symm.trans
    (normalChartModulePullbackComparison_normalized_eval hX Z ordinary ho M A Q f x s rfl ?_)
  intro B z
  apply heq_of_eq
  change _ = (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨B⟩)).hom.app _
  rw [Cat.Hom.toNatIso_hom]

end HodgeAtoms.Stack.CotangentLocal
