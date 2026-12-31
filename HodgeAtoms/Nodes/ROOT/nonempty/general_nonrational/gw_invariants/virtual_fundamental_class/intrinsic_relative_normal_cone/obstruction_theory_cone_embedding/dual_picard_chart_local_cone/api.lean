module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_local_cone
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_local_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scalar_section_scale_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scale_point_as_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.total_space_section_point_scaling

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones
open scoped CartesianMonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- At every test point of the chart, the represented action multiplies
the corresponding section of the vector bundle by the test function. -/
theorem chartConeSection_smul {S W : Scheme.{0}} (p : W ⟶ S)
    (F : FiniteLocallyFreeSheaf W)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent W).obj F.dual).obj)
    (T : Over W) (r : Γ(T.left, ⊤)) (s : Γ((Scheme.Modules.pullback T.hom).obj F.obj, ⊤)) :
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F.dual
    let A := (dualPicardChartSymmetricCone D hD).representedStackAction p
    let i := dualPicardChartConeSchemeIsoTotalSpace F hD
    ∀ x : T.left ⟶ gradedConeScheme (dualPicardChartSymmetricConeAlgebra D hD),
      x ≫ i.hom = (totalSpaceSectionPoint F T s).left →
      ((A.m T.left r).obj ⟨⟨x⟩⟩).down.as ≫ i.hom = (totalSpaceSectionPoint F T (r • s)).left := by
  intro D A i x hx
  have aux (B : GradedQuasicoherentAlgebra W) (e : B = (gradedSymmetricAlgebra W).obj D) :
      let C := (MorphismProperty.Over.forget _ _ W).obj ((gradedRelativeSpec W).obj (op B)).fst
      let j := (eqToIso (congrArg (fun b => ((gradedRelativeSpec W).obj (op b)).fst) e)).hom.left
      ∀ y : T.left ⟶ C.left, y ≫ j = (totalSpaceSectionPoint F T s).left →
        RepresentedCone.scalePoint C (gradedRelativeSpecSMul B) T.left r y ≫ j =
          (totalSpaceSectionPoint F T (r • s)).left := by
    subst B
    intro C j y hy
    change y ≫ 𝟙 _ = _ at hy
    rw [Category.comp_id] at hy
    subst y
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]
    refine (scalePointAsAction (scaling := modObjGradedRelativeSpec ((gradedSymmetricAlgebra W).obj D)) C T r (totalSpaceSectionPoint F T s)).trans ?_
    rw [AffineSpace.homAsOverRingEquiv_symm_apply, totalSpaceSectionPoint_smul, ← gradedRelativeSpecSMul_gradedSymmetricAlgebra]
    rfl
  unfold A PointedContractingA1Action.m
  rw [Cone.representedStackAction_action]
  unfold Cone.representedStackScaling
  rw [dualPicardChartSymmetricCone_scaling]
  let B := (dualPicardChartSymmetricConeAlgebra D hD).B
  let C := (MorphismProperty.Over.forget _ _ W).obj ((gradedRelativeSpec W).obj (op B)).fst
  refine (congrArg (fun g => g ≫ i.hom)
    (scalarSectionScalePoint p C (gradedRelativeSpecSMul B) r ⟨⟨x⟩⟩)).trans ?_
  exact aux _ (dualPicardChartSymmetricConeAlgebra_B D hD) x hx

end HodgeAtoms
