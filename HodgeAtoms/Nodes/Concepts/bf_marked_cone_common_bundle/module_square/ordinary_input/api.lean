module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.ordinary_comparison.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.global_pair.api
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary chart triangle for the module reindexing determined by
the prescribed geometric comparison on identity pairs. -/
theorem markedOrdinaryChartInput {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor) (hr : IsRepresentableWith (HoldsViaSome @Etale) r.hom)
    (V : AlgSpace.{0}) (k : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hk : IsRepresentableWith (HoldsViaSome @Etale) k)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (α : l ≫ r.hom ≅ k) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,k,hk⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l,hl⟩
    let hV := algebraicSpace_isDeligneMumford V
    let F := inducedEtaleRingedToposMorphism r.hom hX hY
    let G := inducedEtaleRingedToposMorphism l hY hV
    let K := inducedEtaleRingedToposMorphism k hX hV
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let A := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z ⋙ normalChartSliceModules hX Z
    let B := SheafOfModules.overFunctor.{1} (ringCatSheaf S) W ⋙ normalChartSliceModules hY W
    let a := etaleRingedToposTwoCellIso hX hV (f := l ≫ r.hom) (g := k) α
    let b := etaleRingedToposCompositionIso r.hom l hX hY hV
    let E := etalePostcompFunctor (X := X) (Y := Y) r.hom hr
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
        let ψ := (Bicategory.associator (B := SchPseudofunctor.{0}) Q.v l r.hom) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v α
        ∀ T x (z : Q.V.obj.obj T), HEq x z → HEq ((δ.hom.app Q).left.α T x).hom
          ((ψ.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z)))) →
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
    ∀ (ε : F.geometric.L ≅ E.sheafPushforwardContinuous (Type 1) I J)
      (γ : Sheaf.modulePullback.{1} R S F ≅ G₀)
      (p₀ : ∀ A, ((sectionPairFunctor r.hom hX hY).obj (E.obj A)).obj.obj (op A)),
      (∀ A, etalePostcompSectionPairToHom hX hY r.hom hr (p₀ A) = 𝟙 (E.obj A)) →
      (∀ (M : Sheaf J (Type 1)) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : M.obj.obj (op (E.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((F.geometric.adj.unit.app M).hom.app (op (E.obj A)) x).hom.app (op A) (p₀ A)) →
      (∀ (adj : Sheaf.modulePullback R S F ⊣ Sheaf.moduleDirectImage F),
        adj = Sheaf.modulePullbackDirectImageAdjunction R S F → ∀ M,
        HEq (U.map (adj.homEquiv M (G₀.obj M) (γ.hom.app M)) ≫
          (eqToIso (Sheaf.moduleDirectImage_comp_underlying F)).hom.app (G₀.obj M))
          (F.geometric.adj.homEquiv (U.obj M) _ (ε.hom.app (U.obj M)))) →
    ∀ (c : Sheaf.modulePullback.{1} R (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor) K ≅ A) (c' : Sheaf.modulePullback.{1} S (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor) G ≅ B),
    normalChartModulePullbackComparison hX Z c → normalChartModulePullbackComparison hY W c' →
    ∀ (M : SheafOfModules.{1} (ringCatSheaf R)),
    c.hom.app M ≫ d.hom.app (L.obj M) ≫ N.map (i.inv.app M) =
      (Sheaf.modulePullbackTwoIso a).inv.app M ≫ (Sheaf.modulePullbackTwoIso b).hom.app M ≫
      (Sheaf.modulePullbackCompIso F G).hom.app M ≫ (Sheaf.modulePullback.{1} S (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor) G).map (γ.hom.app M) ≫ c'.hom.app (G₀.obj M) := by
  refine @fun _ σ j _ i d δ hi hd hδ ε γ p₀ h₀ hε hγ c c' hc hc' M => ?_
  refine markedOrdinaryChartComparison hX hY r.hom hr V k l hk hl α c c' hc hc'
    σ j i d δ hi hd hδ M (γ.hom.app M) ?_
  refine markedGlobalPairEvaluation hX hY r.hom hr p₀ h₀ ε hε σ M (γ.hom.app M) ?_
  exact (heq_of_eq (Sheaf.modulePullbackMateOnTypes_of_adj
    (inducedEtaleRingedToposMorphism r.hom hX hY) _ rfl _ rfl M _ (γ.hom.app M))).trans
      (hγ _ rfl M)

end HodgeAtoms.Stack
