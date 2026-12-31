module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOpenTestSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.recoverChartSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartTestSectionWitness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOpenTestWitness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatTestArrowSlice
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

attribute [local irreducible] normalChartSliceModules schemeEtaleZariskiModulePresheaf Sheaf.moduleDirectImage

set_option cleanup.letToHave false in
/-- On an arrow between open tests, the étale coefficient transition
transports the sections specified by two normalized flat models. -/
theorem chartFlatModuleModel_change {Base : Scheme.{0}}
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
    let pr := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q').base
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (d₀ : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op)
      (a : Z'.object ⟶ Z.object)
      (hV : (down.obj q).base.left = u.U) (hV' : (down.obj q').base.left = u'.U)
      (f : u'.U ⟶ u.U),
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
    (∃ (E : QuasicoherentSheaf (down.obj q).base.left)
        (E' : QuasicoherentSheaf (down.obj q').base.left)
        (δ : (Scheme.Modules.pullback (down.map g).base.left).obj E.obj ⟶ E'.obj)
        (μ : L.obj (r.choose_spec.choose.obj E) ⟶ r'.choose_spec.choose.obj E'),
      HEq E M ∧ HEq E' N ∧ HEq δ d ∧ HEq μ m ∧
      ∀ (B : Over q') (x : (r.choose_spec.choose.obj E).val.obj (op ((Over.map g).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app E').app (op B) (μ.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map δ).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map g).base.left).inv.app E.obj).app ⊤
              (((e.hom.app E).app (op ((Over.map g).obj B)) x).down))) →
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
    ∀ (W : u.U.Opens) (s : M.obj.val.obj (op W)),
    let z := ((schemeEtaleComparisonFunctor u.U).obj (Scheme.Etale.mk (𝟙 u.U))).object
    let z' := ((schemeEtaleComparisonFunctor u'.U).obj (Scheme.Etale.mk (𝟙 u'.U))).object
    let B := (sliceChartFunctor hX Z.object).obj
      ((zariskiRestrictionSiteFunctor (schemeStack u.U).toSchPseudofunctor u.U z.v z.isEtale).obj W)
    let B' := (sliceChartFunctor hX Z'.object).obj
      ((zariskiRestrictionSiteFunctor (schemeStack u'.U).toSchPseudofunctor u'.U z'.v z'.isEtale).obj (f ⁻¹ᵁ W))
    let H := chartSliceModuleDirectImageBaseChangeIso v a g c c' D D' hn
    let x := chartOpenTestSection hX u Y (N := M.obj) t W
    let y := chartOpenTestSection hX u' Y' (N := N.obj) t' (f ⁻¹ᵁ W)
    ∀ k : (Over.map a).obj B' ⟶ B,
      ((H.inv.app (G.obj M) ≫ (Sheaf.moduleDirectImage D'.vA).map m).val.app (op B'))
        (Y.val.map k.op (x s)) = y (d.app _ (f.pullbackSections _ W s)) := by
  with_reducible_and_instances
    refine fun v d₀ a hV hV' f hf c c' _ _ D D' hn M N d m hm t t' ht ht' W s k => ?_
    refine (chartFlatTestArrow_ofSlice F hF hStk site u u' v d₀ a k
      ((u.U.restrictFunctor ⋙ Over.forget u.U).obj W)
      ((u'.U.restrictFunctor ⋙ Over.forget u'.U).obj (f ⁻¹ᵁ W))
      (by with_unfolding_all exact Iso.refl _) (by with_unfolding_all exact Iso.refl _)).elim fun l hnat => ?_
  with_reducible_and_instances
    exact chartTestSection_witness (V := u.U) (V' := u'.U) F site _ a _ v hV hV' f hf
      c c' D D' hn M N d m hm k l _ _ hnat W s _ _
      (chartOpenTest_witness F hF hStk site hX u v d₀ hV c D M _ rfl t ht W)
      (chartOpenTest_witness F hF hStk site hX u' v d₀ hV' c' D' N _ rfl t' ht' (f ⁻¹ᵁ W))

end HodgeAtoms.Stack.CotangentLocal
