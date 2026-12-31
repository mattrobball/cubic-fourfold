module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.pair_inverse.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_coefficient
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- At the identity pair the normalized comparison is the identity on
the module sections over a postcomposed chart. -/
theorem markedIdentityPairEvaluation {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism Z.v hX hY
    let F := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (c : Sheaf.modulePullback R S g ≅ F), normalChartModulePullbackComparison hX Z c →
    ∀ (Q : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
    let A := ((sliceChartFunctor hX Z).obj Q).left
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (x : M.val.obj (op A)),
      (c.hom.app M).val.app (op Q) (etaleSectionPullbackPub Z.v hX hY M A Q
        ⟨𝟙 Q.V, identityPairCell Q.V A.v⟩ x) = x := by
  intro Y hY R S g F c hc Q A M x
  let s : (sectionPairPresheaf Z.v A hX hY).obj (op Q) := ⟨𝟙 Q.V, identityPairCell Q.V A.v⟩
  have hα : ∀ T y, HEq ((Pseudofunctor.StrongTrans.isoApp s.2.symm ⟨T⟩).hom.toNatTrans.app
      (ULift.up (Discrete.mk y))) (((𝟙 A : EtaleSiteHom A A).α T y).hom) := by
    intro T y
    let i := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (identityPairCell Q.V A.v) ⟨T⟩)).app
      (ULift.up (Discrete.mk y))
    have hi : i.hom = 𝟙 _ := by
      simp only [i, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact eq_of_heq (identityPairCell_app Q.V A.v ⟨T⟩ y)
    have h := i.hom_inv_id
    erw [hi, Category.id_comp] at h
    simp only [i, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv] at h
    refine HEq.trans ?_ (heq_of_eq h) |>.trans ?_
    · rw [Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    · change HEq _ ((Pseudofunctor.StrongTrans.isoApp (𝟙 A : EtaleSiteHom A A).iso ⟨T⟩).hom.toNatTrans.app
        (ULift.up (Discrete.mk y)))
      rw [Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
  refine (etaleSection_mateOnTypes Z.v hX hY M (F.obj M) (c.hom.app M) A Q s x).symm.trans ?_
  refine (normalChartModulePullbackComparison_normalized_eval hX Z c hc M A Q (𝟙 A) x s rfl hα).trans ?_
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op A)) x

end HodgeAtoms.Stack
