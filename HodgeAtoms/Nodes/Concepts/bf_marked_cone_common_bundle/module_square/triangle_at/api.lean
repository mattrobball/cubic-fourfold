module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.paste_pair.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.paste_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.id_value.api
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the composite pullback comparison at a chart twisted by a two-cell. -/
theorem markedChartTriangleAt {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{0}) (k : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (α : l ≫ r ≅ k) :
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l,hl⟩
    let hV := algebraicSpace_isDeligneMumford V
    let F := inducedEtaleRingedToposMorphism r hX hY
    let G := inducedEtaleRingedToposMorphism l hY hV
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let B := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W ⋙ normalChartSliceModules hY W
    let a := etaleRingedToposTwoCellIso hX hV (f := l ≫ r) (g := k) α
    let b := etaleRingedToposCompositionIso r l hX hY hV
    ∀ (c' : Sheaf.modulePullback.{1} S (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor) G ≅ B),
    normalChartModulePullbackComparison hY W c' →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (N : SheafOfModules.{1} (ringCatSheaf S))
      (γ : (Sheaf.modulePullback.{1} R S F).obj M ⟶ N)
      (Q : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor),
    let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨Q.V,Q.v.vcomp l,compositionRepresentableEtale Q.v l Q.isEtale hl⟩
    let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨Q.V,U.v.vcomp r,compositionRepresentableEtale U.v r U.isEtale hr⟩
    let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
    let p : (sectionPairPresheaf k T hX hV).obj (op Q) := ⟨𝟙 Q.V, identityPairCell Q.V T.v ≪≫ ψ⟩
    let s : (sectionPairPresheaf r T hX hY).obj (op U) := ⟨𝟙 Q.V, identityPairCell Q.V T.v⟩
    ∀ x : M.val.obj (op T),
    ((Sheaf.modulePullbackTwoIso a).inv.app M ≫ (Sheaf.modulePullbackTwoIso b).hom.app M ≫
      (Sheaf.modulePullbackCompIso F G).hom.app M ≫ (Sheaf.modulePullback _ _ G).map γ ≫
        c'.hom.app N).val.app (op Q) (etaleSectionPullbackPub k hX hV M T Q p x) =
      γ.val.app (op U) (etaleSectionPullbackPub r hX hY M T U s x) := by
  intro W hV F G R S B a b c' hc' M N γ Q U T ψ p s x
  let t : (sectionPairPresheaf l U hY hV).obj (op Q) := ⟨𝟙 Q.V, identityPairCell Q.V U.v⟩
  have ht := markedPastedSectionValue r l k hX hY hV α T U Q s t M N γ x
  have hp := markedPastedIdentityPair hX hY hV r l hr hl Q
  have hq : (let v := etaleCompositeSectionPair r l hX hY hV T U Q s t
             (⟨v.1, v.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α⟩ :
               (sectionPairPresheaf k T hX hV).obj (op Q))) = p := by
    dsimp only
    erw [hp, Iso.trans_assoc]
  rw [hq] at ht
  exact (congrArg (fun z => (c'.hom.app N).val.app (op Q) z) ht).trans
    (markedIdentityPairEvaluation hY W c' hc' Q N _)

end HodgeAtoms.Stack
