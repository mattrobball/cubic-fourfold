module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.paste_pair.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.paste_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_pair.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.id_value.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.triangle_at.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.ordinary_triangle.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_modules.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chart triangle with the normalized reindexing isomorphisms on modules. -/
theorem markedOrdinaryChartValue {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{0}) (k : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hk : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (α : l ≫ r ≅ k) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,k,hk⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l,hl⟩
    let F := inducedEtaleRingedToposMorphism r hX hY
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let E := etalePostcompFunctor (X := X) (Y := Y) r hr
    let J := etaleTopology X.toSchPseudofunctor
    let I := etaleTopology Y.toSchPseudofunctor
    ∀ [E.IsContinuous I J] (σ : E.op ⋙ R.obj ≅ S.obj) (j : E.obj W ≅ Z),
    let D := Over.post (X := W) E ⋙ Over.map j.hom
    ∀ [D.IsContinuous (I.over W) (J.over Z)],
    let aslice : D.op ⋙ (R.over Z).obj ≅ (S.over W).obj :=
      Functor.isoWhiskerLeft (Over.forget W).op σ
    let G₀ := SheafOfModules.pushforward.{1} (F := E) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight σ.inv (forget₂ CommRingCat RingCat.{1})⟩
    let P := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over Z))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{1})⟩
    let L := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z
    let L' := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W
    let N := normalChartSliceModules hY W
    ∀ (i : G₀ ⋙ L' ≅ L ⋙ P) (d : normalChartSliceModules hX Z ≅ P ⋙ N)
      (δ : sliceChartFunctor hY W ⋙ D ≅ sliceChartFunctor hX Z),
      (∀ M (V : Over W) m, (i.hom.app M).val.app (op V) m = m) →
      (∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (δ.hom.app Q).op x) →
      (∀ Q, HEq (δ.hom.app Q).left.φ (𝟙 Q.V) ∧
        let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
        ∀ T x (z : Q.V.obj.obj T), HEq x z → HEq ((δ.hom.app Q).left.α T x).hom
          ((ψ.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)))) →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R))
      (γ : (Sheaf.modulePullback.{1} R S F).obj M ⟶ G₀.obj M),
      (∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
          ⟨U.V,U.v.vcomp r,compositionRepresentableEtale U.v r U.isEtale hr⟩
        ∀ x : M.val.obj (op T), HEq (γ.val.app (op U) (etaleSectionPullbackPub r hX hY M T U
          ⟨𝟙 U.V, identityPairCell U.V T.v⟩ x)) x) →
    (∀ Q : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor,
      let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨Q.V,Q.v.vcomp l,compositionRepresentableEtale Q.v l Q.isEtale hl⟩
      let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        ⟨Q.V,U.v.vcomp r,compositionRepresentableEtale U.v r U.isEtale hr⟩
      let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
      ∃ j : T ≅ ((sliceChartFunctor hX Z).obj Q).left, HEq j.hom.φ (𝟙 Q.V) ∧
        (∀ P x, HEq (j.hom.α P x).hom ((ψ.hom.as.app ⟨P⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) ∧
        ∀ y, (d.hom.app (L.obj M) ≫ N.map (i.inv.app M)).val.app (op Q) y = γ.val.app (op U) (etaleSectionPullbackPub r hX hY M T U
          ⟨𝟙 Q.V, identityPairCell Q.V T.v⟩ (M.val.map j.hom.op y))) := by
  intro Z W F R S E J I _ σ j D _ aslice G₀ P L L' N i d δ hi hd hδ M γ hγ Q U T ψ
  let w := (Over.forget Z).mapIso (δ.app Q)
  refine ⟨w,(hδ Q).1,fun T x => (hδ Q).2 T x x HEq.rfl,?_⟩
  intro y
  let V₀ := (sliceChartFunctor hY W).obj Q
  have hinv : ∀ z, (i.inv.app M).val.app (op V₀) z = z := by
    intro z
    have eq := congrArg (fun f => f.val.app (op V₀) z) (i.inv_hom_id_app M)
    exact (hi M V₀ _).symm.trans eq
  exact (hinv ((d.hom.app (L.obj M)).val.app (op Q) y)).trans
    ((hd (L.obj M) Q y).trans (eq_of_heq (hγ U (M.val.map w.hom.op y))).symm)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chart triangle with the normalized reindexing isomorphisms on modules. -/
theorem markedOrdinaryChartComparison {X Y : StackInGroupoids.{0}}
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
    let E := etalePostcompFunctor (X := X) (Y := Y) r hr
    let J := etaleTopology X.toSchPseudofunctor
    let I := etaleTopology Y.toSchPseudofunctor
    ∀ [E.IsContinuous I J] (σ : E.op ⋙ R.obj ≅ S.obj) (j : E.obj W ≅ Z),
    let D := Over.post (X := W) E ⋙ Over.map j.hom
    ∀ [D.IsContinuous (I.over W) (J.over Z)],
    let aslice : D.op ⋙ (R.over Z).obj ≅ (S.over W).obj :=
      Functor.isoWhiskerLeft (Over.forget W).op σ
    let G₀ := SheafOfModules.pushforward.{1} (F := E) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight σ.inv (forget₂ CommRingCat RingCat.{1})⟩
    let P := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over Z))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{1})⟩
    let L := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z
    let L' := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W
    let N := normalChartSliceModules hY W
    ∀ (i : G₀ ⋙ L' ≅ L ⋙ P) (d : normalChartSliceModules hX Z ≅ P ⋙ N)
      (δ : sliceChartFunctor hY W ⋙ D ≅ sliceChartFunctor hX Z),
      (∀ M (V : Over W) m, (i.hom.app M).val.app (op V) m = m) →
      (∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (δ.hom.app Q).op x) →
      (∀ Q, HEq (δ.hom.app Q).left.φ (𝟙 Q.V) ∧
        let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
        ∀ T x (z : Q.V.obj.obj T), HEq x z → HEq ((δ.hom.app Q).left.α T x).hom
          ((ψ.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)))) →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R))
      (γ : (Sheaf.modulePullback.{1} R S F).obj M ⟶ G₀.obj M),
      (∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        let T : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
          ⟨U.V,U.v.vcomp r,compositionRepresentableEtale U.v r U.isEtale hr⟩
        ∀ x : M.val.obj (op T), HEq (γ.val.app (op U) (etaleSectionPullbackPub r hX hY M T U
          ⟨𝟙 U.V, identityPairCell U.V T.v⟩ x)) x) →
    c.hom.app M ≫ d.hom.app (L.obj M) ≫ N.map (i.inv.app M) =
      (Sheaf.modulePullbackTwoIso a).inv.app M ≫ (Sheaf.modulePullbackTwoIso b).hom.app M ≫
      (Sheaf.modulePullbackCompIso F G).hom.app M ≫ (Sheaf.modulePullback.{1} S (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor) G).map γ ≫ c'.hom.app (G₀.obj M) := by
  refine @fun c c' hc hc' _ σ j _ i d δ hi hd hδ M γ hγ => ?_
  exact markedChartModuleTriangle hX hY r hr V k l hk hl α c c' hc hc' M _ γ _ (markedOrdinaryChartValue hX hY r hr V k l hk hl α σ j i d δ hi hd hδ M γ hγ)

end HodgeAtoms.Stack
