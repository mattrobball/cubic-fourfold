module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.open_model.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_modules.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.native_section.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A comparison on native sections carries any two compatible markings of the
conormal module to each other, via the canonical pullback of the ideal. -/
@[blueprint "HodgeAtoms.Stack.markedChartConormalMate"]
theorem markedChartConormalMate {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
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
    ∀ (M : SheafOfModules.{1} (ringCatSheaf (R.over V)))
      (N : SheafOfModules.{1} (ringCatSheaf (S.over W))) (b : K.obj M ⟶ N),
    let L := i.conormal
    let Ω := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let lift : uliftModulePresheaf.{1} U.ringCatSheaf.obj Ω.val ⟶
        uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf U.ringCatSheaf.obj).map
          i.conormalObjIsoPullbackKer.inv.val) AddCommGrpCat.uliftFunctor.{1, 0})
        (fun Q a x => congrArg ULift.up ((i.conormalObjIsoPullbackKer.inv.val.app Q).hom.map_smul a x.down))
    ∀ (fixes : (uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M)) → Prop)
      (fixes' : (uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)) → Prop),
    (∀ (j : sliceChartFunctor hZ W ⋙ D ≅ sliceChartFunctor hY V),
      ∀ (u : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (A.obj M))
      (v : uliftModulePresheaf.{1} U.ringCatSheaf.obj L.obj.val ≅
          schemeEtaleZariskiModulePresheaf U (B.obj N)),
      fixes u → fixes' v →
      ∀ (O : U.Opens) (s : L.obj.val.obj (op O)),
      let Q := opens.obj O
      b.val.app (op ((sliceChartFunctor hZ W).obj Q))
        (M.val.map (j.hom.app Q).op (markedChartOpenValue hY l hl M O (u.hom.app (op O) (ULift.up s)))) =
        markedChartOpenValue hZ l' hl' N O (v.hom.app (op O) (ULift.up s))) →
    ∀ (j : sliceChartFunctor hZ W ⋙ D ≅ sliceChartFunctor hY V) (d : A ≅ K ⋙ B),
    (∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (j.hom.app Q).op x) →
    ∀ (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        Ω.val ≅ schemeEtaleZariskiModulePresheaf U (A.obj M))
      (r' : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        Ω.val ≅ schemeEtaleZariskiModulePresheaf U (B.obj N)),
    (∃ u, fixes u ∧ HEq r.hom (lift ≫ u.hom)) →
    (∃ v, fixes' v ∧ HEq r'.hom (lift ≫ v.hom)) →
    ∀ (O : U.Opens) (s : Ω.val.obj (op O)),
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism U)).map
        (d.hom.app M ≫ B.map b)).val.app (op (AsSmall.equiv.functor.obj O))
          (r.hom.app (op O) (ULift.up s)) = r'.hom.app (op O) (ULift.up s) := by
  intro V W R S A B tr opens D _ a K M N b L Ω lift fixes fixes' hn j d hd r r' hr hr'
  obtain ⟨u, hu, eu⟩ := hr
  obtain ⟨v, hv, ev⟩ := hr'
  exact markedConormalMateSections Ω L lift hY hZ l l' hl hl' D a j d M N b
    (hd M) u v (hn j u v hu hv) r r' eu ev

end HodgeAtoms.Stack
