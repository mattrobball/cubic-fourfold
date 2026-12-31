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
/-- The normalized comparison followed by restriction along the chart
arrow recovers the section at the corresponding section pair. -/
theorem markedChartPairEvaluation {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let Y := ofAlgSpace Z.V
    let hY := algebraicSpace_isDeligneMumford Z.V
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism Z.v hX hY
    let F := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    ∀ (c : Sheaf.modulePullback R S g ≅ F), normalChartModulePullbackComparison hX Z c →
    ∀ (Q : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (l : (ofAlgSpace Q.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l)
      (α : l ≅ Q.v ≫ Z.v),
    let A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨Q.V,l,e⟩
    let B := ((sliceChartFunctor hX Z).obj Q).left
    ∀ (a : A ⟶ B), HEq a.φ (𝟙 Q.V) →
      (∀ T x, HEq (a.α T x).hom ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (x : M.val.obj (op A)),
      M.val.map a.op ((c.hom.app M).val.app (op Q) (etaleSectionPullbackPub Z.v hX hY M A Q
        ⟨𝟙 Q.V, identityPairCell Q.V l ≪≫ α⟩ x)) = x := by
  intro Y hY R S g F c hc Q l e α A B a ha hx M x
  let s : (sectionPairPresheaf Z.v A hX hY).obj (op Q) := ⟨𝟙 Q.V, identityPairCell Q.V l ≪≫ α⟩
  let b : EtaleSiteHom B A := ⟨𝟙 Q.V, s.2.symm⟩
  have hb := markedChartPairInverse Q.V l (Q.v ≫ Z.v) e B.isEtale α a ha hx
  have he : (c.hom.app M).val.app (op Q) (etaleSectionPullbackPub Z.v hX hY M A Q s x) =
      M.val.map (show B ⟶ A from b).op x :=
    (etaleSection_mateOnTypes Z.v hX hY M (F.obj M) (c.hom.app M) A Q s x).symm.trans
      (normalChartModulePullbackComparison_normalized_eval hX Z c hc M A Q b x s rfl
        (fun _ _ => HEq.rfl))
  refine (congrArg (fun y => M.val.map a.op y) he).trans ?_
  change a ≫ (show B ⟶ A from b) = 𝟙 A at hb
  have eq := congrArg (fun k => M.val.presheaf.map k.op x) hb
  simp only [op_comp, op_id, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at eq
  exact eq

end HodgeAtoms.Stack
