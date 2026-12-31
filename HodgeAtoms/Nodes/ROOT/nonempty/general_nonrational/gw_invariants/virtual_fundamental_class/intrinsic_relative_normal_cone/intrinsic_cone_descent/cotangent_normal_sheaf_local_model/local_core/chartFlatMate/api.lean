module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatModelChange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverMate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

attribute [local irreducible] schemeEtaleZariskiModulePresheaf Sheaf.moduleDirectImage

attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option cleanup.letToHave false in
/-- A flat section change computes the slice transition on each open test of a chart change. -/
theorem chartFlatModuleModel_slice {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (u u' : RelativeConeEmbeddingChart p) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let Z := normalSheafChartEtaleObject u
    let Z' := normalSheafChartEtaleObject u'
    let q := qb.obj Z
    let q' := qb.obj Z'
    let r := flatSlice_vectorModuleRealization F site q
    let r' := flatSlice_vectorModuleRealization F site q'
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d₀ : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (f : u'.U ⟶ u.U)
      (cell : (show (schemeStack u'.U).toSchPseudofunctor ⟶ X from u'.toSource) ≅ schemeStackMap f ≫ u.toSource)
      (_h : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap f)),
    let a : Z'.object ⟶ Z.object := (⟨AlgSpace.ofScheme.map f, cell⟩ : EtaleSiteHom Z'.object Z.object)
    ∀ (hV : (down.obj q).base.left = u.U) (hV' : (down.obj q').base.left = u'.U),
    let g := qb.map (X := Z') (Y := Z) (InducedCategory.homMk a)
    (down.map g).base.left ≫ eqToHom hV = eqToHom hV' ≫ f →
    let G : QuasicoherentSheaf u.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hV ▸ r.choose_spec.choose
    let G' : QuasicoherentSheaf u'.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hV' ▸ r'.choose_spec.choose
    ∀ (c : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z.object)) ⟶
          (presheafToSheaf K (Type 1)).obj (yoneda.obj q))
      (c' : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z'.object)) ⟶
          (presheafToSheaf K (Type 1)).obj (yoneda.obj q'))
    [IsIso c] [IsIso c'] (D : ChartSliceData R O v Z.object q c)
      (D' : ChartSliceData R O v Z'.object q' c')
      (hn : v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map a)) ≫ c =
        c' ≫ (presheafToSheaf K (Type 1)).map (yoneda.map g)),
    let L := SheafOfModules.overMap (ringCatSheaf O) g
    ∀ (M : QuasicoherentSheaf u.U) (N : QuasicoherentSheaf u'.U)
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (m : L.obj (G.obj M) ⟶ G'.obj N),
    @chartFlatSectionChange Base F (fun T => hF (op T)) site q q' g u.U u'.U f M N d _ m →
    let Y := (Sheaf.moduleDirectImage D.vA).obj (G.obj M)
    let Y' := (Sheaf.moduleDirectImage D'.vA).obj (G'.obj N)
    let E := (normalChartSliceModules hX Z.object).obj Y
    let E' := (normalChartSliceModules hX Z'.object).obj Y'
    ∀ (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj M.obj.val ≅
        schemeEtaleZariskiModulePresheaf u.U E)
      (t' : uliftModulePresheaf.{1} u'.U.ringCatSheaf.obj N.obj.val ≅
        schemeEtaleZariskiModulePresheaf u'.U E'),
    isChartFlatModuleModel F hF hStk site hX u M v d₀ D.rEt D.rFl D.vA D.square D.eEt D.eFl
      hV (G.obj M) rfl t →
    isChartFlatModuleModel F hF hStk site hX u' N v d₀ D'.rEt D'.rFl D'.vA D'.square D'.eEt D'.eFl
      hV' (G'.obj N) rfl t' →
    let BCI := chartSliceModuleDirectImageBaseChangeIso v a g c c' D D' hn
    ∀ (β : (SheafOfModules.overMap.{1} (ringCatSheaf R) a).obj Y ⟶ Y'),
    β = BCI.inv.app (G.obj M) ≫ (Sheaf.moduleDirectImage D'.vA).map m →
    ∀ (W : u.U.Opens) (s : M.obj.val.obj (op W)),
    let z := ((schemeEtaleComparisonFunctor u.U).obj (Scheme.Etale.mk (𝟙 u.U))).object
    let z' := ((schemeEtaleComparisonFunctor u'.U).obj (Scheme.Etale.mk (𝟙 u'.U))).object
    let B := (sliceChartFunctor hX Z.object).obj
      ((zariskiRestrictionSiteFunctor (schemeStack u.U).toSchPseudofunctor u.U z.v z.isEtale).obj W)
    let B' := (sliceChartFunctor hX Z'.object).obj
      ((zariskiRestrictionSiteFunctor (schemeStack u'.U).toSchPseudofunctor u'.U z'.v z'.isEtale).obj (f ⁻¹ᵁ W))
    ∀ l : (Over.map a).obj B' ⟶ B,
      β.val.app (op B') (Y.val.map l.op (chartOpenTestSection hX u Y (N := M.obj) t W s)) =
        chartOpenTestSection hX u' Y' (N := N.obj) t' (f ⁻¹ᵁ W) (d.app _ (f.pullbackSections _ W s)) := by
  with_reducible_and_instances
    refine fun v d₀ f cell h hV hV' hf c c' _ _ D D' hn M N d m hm t t' ht ht' β hβ => ?_
    subst β
    exact chartFlatModuleModel_change F hF hStk site hX u u' v d₀
      (⟨AlgSpace.ofScheme.map f, cell⟩ : EtaleSiteHom _ _) hV hV' f hf c c' D D' hn M N d m
        (by unfold chartFlatSectionChange at hm; exact hm) t t' ht ht'
end HodgeAtoms.Stack.CotangentLocal
