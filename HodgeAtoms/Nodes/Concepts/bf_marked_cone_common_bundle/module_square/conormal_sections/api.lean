module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.open_model.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_modules.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false in
/-- A comparison on open sections of the direct images respects the two
conormal identifications after passage to the pullback of the ideal. -/
theorem markedConormalMateSections {U : Scheme.{0}} (Ω : U.Modules) (L : QuasicoherentSheaf U)
    (lift : uliftModulePresheaf.{1} U.ringCatSheaf.obj
      Ω.val ⟶
        uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val)
    {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (l : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (l' : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hl : IsRepresentableWith (HoldsViaSome @Etale) l)
    (hl' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l,hl⟩
    let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U,l',hl'⟩
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing Z.toSchPseudofunctor
    let A := normalChartSliceModules hY V
    let B := normalChartSliceModules hZ W
    let tr := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let opens := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U tr.v tr.isEtale
    ∀ (D : Over W ⥤ Over V) [D.IsContinuous ((etaleTopology Z.toSchPseudofunctor).over W)
      ((etaleTopology Y.toSchPseudofunctor).over V)]
      (a : D.op ⋙ (R.over V).obj ≅ (S.over W).obj),
    let K := SheafOfModules.pushforward.{1} (F := D) (R := ringCatSheaf (R.over V))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ (j : sliceChartFunctor hZ W ⋙ D ≅ sliceChartFunctor hY V)
      (d : A ≅ K ⋙ B) (M : SheafOfModules.{1} (ringCatSheaf (R.over V)))
      (N : SheafOfModules.{1} (ringCatSheaf (S.over W))) (b : K.obj M ⟶ N),
    (∀ Q x, (d.hom.app M).val.app (op Q) x = M.val.map (j.hom.app Q).op x) →
    ∀ (u : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M))
      (v : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)),
    (∀ (O : U.Opens) (s : L.obj.val.obj (op O)),
      let Q := opens.obj O
      b.val.app (op ((sliceChartFunctor hZ W).obj Q))
        (M.val.map (j.hom.app Q).op (u.hom.app (op O) (ULift.up s))) =
        v.hom.app (op O) (ULift.up s)) →
    ∀ (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        Ω.val ≅ schemeEtaleZariskiModulePresheaf U (A.obj M))
      (r' : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        Ω.val ≅ schemeEtaleZariskiModulePresheaf U (B.obj N)),
    HEq r.hom (lift ≫ u.hom) → HEq r'.hom (lift ≫ v.hom) →
    ∀ (O : U.Opens) (s : Ω.val.obj (op O)),
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map
        (d.hom.app M ≫ B.map b)).val.app (op (AsSmall.equiv.functor.obj O))
          (r.hom.app (op O) (ULift.up s)) = r'.hom.app (op O) (ULift.up s) := by
  intro V W R S A B tr opens D _ a K j d M N b hd u v hv r r' hr hr' O s
  rw [eq_of_heq hr,eq_of_heq hr']
  let y := (lift.app (op O) (ULift.up s)).down
  let Q := opens.obj O
  have H := hd Q (u.hom.app (op O) (ULift.up y))
  exact (congrArg (fun z => b.val.app (op ((sliceChartFunctor hZ W).obj Q)) z) H).trans (hv O y)

end HodgeAtoms.Stack
