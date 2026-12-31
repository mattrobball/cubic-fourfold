module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.paste_pair.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.paste_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_pair.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.id_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.triangle_at.api
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
/-- The comparison from chart reindexing agrees with the ordinary
pullback comparison for the chart triangle. -/
theorem markedChartModuleTriangle {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{0}) (k : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hk : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (α : l ≫ r ≅ k) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,k,hk⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l,hl⟩
    let hV := algebraicSpace_isDeligneMumford V
    let F := inducedEtaleRingedToposMorphism r hX hY
    let G := inducedEtaleRingedToposMorphism l hY hV
    let K := inducedEtaleRingedToposMorphism k hX hV
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let A := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let B := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W ⋙ normalChartSliceModules hY W
    let a := etaleRingedToposTwoCellIso hX hV (f := l ≫ r) (g := k) α
    let b := etaleRingedToposCompositionIso r l hX hY hV
    ∀ (c : Sheaf.modulePullback.{1} R (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor) K ≅ A) (c' : Sheaf.modulePullback.{1} S (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor) G ≅ B),
    normalChartModulePullbackComparison hX Z c → normalChartModulePullbackComparison hY W c' →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (N : SheafOfModules.{1} (ringCatSheaf S))
      (γ : (Sheaf.modulePullback.{1} R S F).obj M ⟶ N) (d : A.obj M ⟶ B.obj N),
    (∀ Q : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor,
      let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨Q.V,Q.v.vcomp l,compositionRepresentableEtale Q.v l Q.isEtale hl⟩
      let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨Q.V,U.v.vcomp r,compositionRepresentableEtale U.v r U.isEtale hr⟩
      let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
      ∃ j : T ≅ ((sliceChartFunctor hX Z).obj Q).left, HEq j.hom.φ (𝟙 Q.V) ∧
        (∀ P x, HEq (j.hom.α P x).hom ((ψ.hom.as.app ⟨P⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) ∧
        ∀ y, d.val.app (op Q) y = γ.val.app (op U) (etaleSectionPullbackPub r hX hY M T U
          ⟨𝟙 Q.V, identityPairCell Q.V T.v⟩ (M.val.map j.hom.op y))) →
    c.hom.app M ≫ d =
      (Sheaf.modulePullbackTwoIso a).inv.app M ≫ (Sheaf.modulePullbackTwoIso b).hom.app M ≫
      (Sheaf.modulePullbackCompIso F G).hom.app M ≫ (Sheaf.modulePullback.{1} S (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor) G).map γ ≫ c'.hom.app N := by
  intro Z W hV F G K R S A B a b c c' hc hc' M N γ d hd
  refine SheafOfModules.Hom.ext (PresheafOfModules.Hom.ext (funext fun Q₀ => ConcreteCategory.hom_ext _ _ fun y => ?_))
  let Q := Q₀.unop
  let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨Q.V,Q.v.vcomp l,compositionRepresentableEtale Q.v l Q.isEtale hl⟩
  let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨Q.V,U.v.vcomp r,compositionRepresentableEtale U.v r U.isEtale hr⟩
  let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
  refine Exists.elim (hd Q) fun j hjj => ?_
  have hj := hjj.1
  have hα := hjj.2.1
  have hval := hjj.2.2
  let s : (sectionPairPresheaf r T hX hY).obj (op U) := ⟨𝟙 Q.V, identityPairCell Q.V T.v⟩
  let x := M.val.map j.hom.op ((c.hom.app M).val.app (op Q) y)
  let p : (sectionPairPresheaf k T hX hV).obj (op Q) := ⟨𝟙 Q.V, identityPairCell Q.V T.v ≪≫ ψ⟩
  have he := markedChartPairEvaluation hX Z c hc Q T.v T.isEtale ψ j.hom hj hα M x
  have hy : etaleSectionPullbackPub k hX hV M T Q p x = y := by
    have hi := (ConcreteCategory.bijective_of_isIso (M.val.presheaf.map j.hom.op)).injective he
    have hv (z) := congrArg (fun m => m.val.app (op Q) z) (c.hom_inv_id_app M)
    exact (hv _).symm.trans ((congrArg (fun m => (c.inv.app M).val.app (op Q) m) hi).trans (hv y))
  have ht := markedChartTriangleAt hX hY r hr V k l hl α c' hc' M N γ Q x
  erw [hy] at ht
  exact (hval _).trans ht.symm

end HodgeAtoms.Stack
