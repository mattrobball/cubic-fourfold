module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartQuotientTranspose

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatSquareInternalHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPush
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSectionChange.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

open CategoryTheory.Sheaf MonoidalClosed
/-- A transposed quotient comparison produces a flat square respecting sections and both dual evaluations. -/
theorem flatSliceChartSquareTranspose
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    letI T := site.structureSheafAsSmall.{0,1,1}
    letI down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    ∀ {V V' : Scheme.{0}} (hV : (down.obj U).base.left = V) (hV' : (down.obj U').base.left = V')
      (f : V' ⟶ V), (down.map g).base.left ≫ eqToHom hV = eqToHom hV' ≫ f →
    letI r := flatSlice_vectorModuleRealization F site U
    letI r' := flatSlice_vectorModuleRealization F site U'
    letI G : QuasicoherentSheaf V ⥤ SheafOfModules.{1} (ringCatSheaf (T.over U)) :=
      hV ▸ r.choose_spec.choose
    letI G' : QuasicoherentSheaf V' ⥤ SheafOfModules.{1} (ringCatSheaf (T.over U')) :=
      hV' ▸ r'.choose_spec.choose
    ∀ {M H : QuasicoherentSheaf V} {N K : QuasicoherentSheaf V'}
      (u : M ⟶ H) (v : N ⟶ K)
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (k : (Scheme.Modules.pullback f).obj H.obj ⟶ K.obj),
      (Scheme.Modules.pullback f).map u.hom ≫ k = d ≫ v.hom →
    letI au := (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).mapArrow.obj (Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} (ringCatSheaf (T.over U))))).map (G.map u).op))
    letI av := (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).mapArrow.obj (Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} (ringCatSheaf (T.over U'))))).map (G'.map v).op))
    ∀ (p : (normalSheafChartTests F U hV).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X ⋙ uliftFunctor.{1,0} ≅
        (au.right).obj ⋙ forget AddCommGrpCat.{1})
      (p' : (normalSheafChartTests F U' hV').op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X ⋙ uliftFunctor.{1,0} ≅
        (av.right).obj ⋙ forget AddCommGrpCat.{1})
      (q : (normalSheafChartTests F U hV).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H)).X ⋙ uliftFunctor.{1,0} ≅
        (au.left).obj ⋙ forget AddCommGrpCat.{1})
      (q' : (normalSheafChartTests F U' hV').op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op K)).X ⋙ uliftFunctor.{1,0} ≅
        (av.left).obj ⋙ forget AddCommGrpCat.{1}),
    isChartFlatDualPointIdentification F site U hV M (fun B x => p.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' hV' N (fun B x => p'.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U hV H (fun B x => q.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' hV' K (fun B x => q'.hom.app (op B) (ULift.up x)) →
    letI J := down.inducedTopology site.siteTopology
    ∀ (τ : abelianQuotientStack (J.over U') av.left av.right av.hom ⟶
        (Over.map g).op.toPseudofunctor.comp (abelianQuotientStack (J.over U) au.left au.right au.hom)),
    IsTransposedChartPush F g hV hV' (specMap f H K k) (specMap f M N d) q p q' p' τ →
    (by
      with_reducible_and_instances
        exact IsModuleQuotientTranspose J g T (G.map u) (G'.map v) τ
          (fun {_} x => chartFlatSectionChange F site g (f := f) M N d x)
          (fun {_} x => chartFlatSectionChange F site g (f := f) H K k x) : Prop) := by
  with_reducible_and_instances
    refine fun {V V'} hV hV' f hf {M H N K} u v d k comm p p' q q' hp hp' hq hq' τ hτ => ?_
    unfold IsModuleQuotientTranspose
    refine hτ.exists_transpose.elim fun l hl => hl.elim fun r hr => hr.elim fun w hw => ?_
    refine ⟨l, r, w, hw.2.2, ?_⟩
    refine (flatSliceChartSquareInternalHom F site g hV hV' f hf u v d k comm
      p p' q q' l r hp hp' hq hq' ?_ ?_).elim fun s hs => ?_
  · exact hw.2.1
  · exact hw.1
  · with_reducible_and_instances
      exact ⟨s, chartFlatSectionChange_of_sections F site g (f := f) M N d s.left hs.1,
        chartFlatSectionChange_of_sections F site g (f := f) H K k s.right hs.2.1, hs.2.2⟩

end HodgeAtoms.Stack.CotangentLocal
