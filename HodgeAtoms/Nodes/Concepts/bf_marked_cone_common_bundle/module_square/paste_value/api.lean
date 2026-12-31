module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.pair_inverse.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_coefficient
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.normalChartModulePullbackComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary pullback comparison across a triangle of stack maps
evaluates a section at a pasted pair by two successive pullbacks. -/
theorem markedPastedSectionValue {X Y Z : StackInGroupoids.{0}}
    (r : StackInGroupoids.Hom Y X) (l : StackInGroupoids.Hom Z Y)
    (k : StackInGroupoids.Hom Z X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (l.vcomp r) k)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (s : (sectionPairPresheaf r V hX hY).obj (op U))
    (t : (sectionPairPresheaf l U hY hZ).obj (op W)) :
    let F := inducedEtaleRingedToposMorphism r hX hY
    let G := inducedEtaleRingedToposMorphism l hY hZ
    let a := etaleRingedToposTwoCellIso hX hZ (f := l.vcomp r) (g := k) α
    let b := etaleRingedToposCompositionIso r l hX hY hZ
    let p := etaleCompositeSectionPair r l hX hY hZ V U W s t
    let q : (sectionPairPresheaf k V hX hZ).obj (op W) :=
      ⟨p.1, p.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) W.v α⟩
    ∀ (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
      (N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (γ : (Sheaf.modulePullback _ _ F).obj M ⟶ N)
      (x : M.val.obj (op V)),
    ((Sheaf.modulePullbackTwoIso a).inv.app M ≫ (Sheaf.modulePullbackTwoIso b).hom.app M ≫
      (Sheaf.modulePullbackCompIso F G).hom.app M ≫ (Sheaf.modulePullback _ _ G).map γ).val.app
      (op W) (etaleSectionPullbackPub k hX hZ M V W q x) =
      etaleSectionPullbackPub l hY hZ N U W t
        (γ.val.app (op U) (etaleSectionPullbackPub r hX hY M V U s x)) := by
  intro F G a b p q M N γ x
  have hq : (⟨q.1, q.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) W.v α.symm⟩ :
      (sectionPairPresheaf (l.vcomp r) V hX hZ).obj (op W)) = p := by
    change (⟨p.1, (p.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) W.v α) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) W.v α).symm⟩ : (sectionPairPresheaf (l.vcomp r) V hX hZ).obj (op W)) = p
    simp
  have h := etaleSectionPullbackPub_twoIso_pub hX hZ α M V W q x
  rw [hq] at h
  have h₁ := etaleSectionPullbackPub_comp_pub r l hX hY hZ M V U W s t x
  have h₂ := etaleSectionPullbackPub_naturality_pub l hY hZ γ U W t
    (etaleSectionPullbackPub r hX hY M V U s x)
  rw [← h]
  have hh := congrArg (fun f => f.val.app (op W)
    (etaleSectionPullbackPub (l.vcomp r) hX hZ M V W p x))
    ((Sheaf.modulePullbackTwoIso a).hom_inv_id_app M)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
    SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] at hh ⊢
  erw [hh, h₁]
  exact h₂.symm

end HodgeAtoms.Stack
