module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartLeftMate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartRightMate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatMate.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

attribute [local irreducible] schemeEtaleZariskiModulePresheaf Sheaf.moduleDirectImage

attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option cleanup.letToHave false in
/-- The two mates of the flat comparison act on ideal and differential sections
by the conormal square and the prescribed transition, respectively. -/
theorem chartFlatComparison_mates {Base : Scheme.{0}}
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
      (h : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap f)),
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

    let U := Z.object
    let V := Z'.object
    let u₀ : StackInGroupoids.Hom (ofAlgSpace V.V) (ofAlgSpace U.V) := Pseudofunctor.ofPresheafMap a.φ.hom
    let Z₀ : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨V.V, u₀, h⟩
    let L₀ := sliceChartFunctor hX V ⋙ Over.map a
    let R₀ := sliceChartFunctor (algebraicSpace_isDeligneMumford U.V) Z₀ ⋙
      Over.forget Z₀ ⋙ sliceChartFunctor hX U
    let hU := algebraicSpace_isDeligneMumford U.V
    let hV₀ := algebraicSpace_isDeligneMumford V.V
    let RX := structureSheafCommRing X
    let RU := structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor
    let RV := structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor
    let T := normalChartSliceModules hX U
    let T₂ := normalChartSliceModules hX V
    let W := normalChartSliceModules hU Z₀
    let P₁ := Sheaf.modulePullback.{1} RU RV (inducedEtaleRingedToposMorphism u₀ hU hV₀)
    let P₀ := SheafOfModules.overMap.{1} (ringCatSheaf RX) a
    ∀ (j : P₁ ≅ SheafOfModules.overFunctor (ringCatSheaf RU) Z₀ ⋙ W),
      normalChartModulePullbackComparison hU Z₀ j →
    ∀ (e : L₀ ≅ R₀) (ac : T ⋙ SheafOfModules.overFunctor (ringCatSheaf RU) Z₀ ⋙ W ≅ P₀ ⋙ T₂),
    (∀ M Q (x : M.val.obj (op (R₀.obj Q))),
        ((ac.hom.app M).val.app (op Q)) x = M.val.map (e.hom.app Q).op x) →
    let α : T ⋙ P₁ ≅ P₀ ⋙ T₂ := Functor.isoWhiskerLeft T j ≪≫ ac

    let _hi := u.isClosedImmersion
    let _hi' := u'.isClosedImmersion
    ∀ (r₀ : u'.P ⟶ u.P) (w : u'.i ≫ r₀ = f ≫ u.i)
      (H : QuasicoherentSheaf u.U) (H' : QuasicoherentSheaf u'.U)
      (dG : (Scheme.Modules.pullback f).obj H.obj ⟶ H'.obj),
    let M := u.i.conormal
    let N := u'.i.conormal
    let d := conormalSquareMap w
    let I := (Scheme.Modules.pullback u.i).obj u.i.ker.sheaf
    let I' := (Scheme.Modules.pullback u'.i).obj u'.i.ker.sheaf
    let Y := G ⋙ Sheaf.moduleDirectImage D.vA
    let Y' := G' ⋙ Sheaf.moduleDirectImage D'.vA
    let fixes (B : QuasicoherentSheaf u.U) := isChartFlatModuleModel F hF hStk site hX u B
      v d₀ D.rEt D.rFl D.vA D.square D.eEt D.eFl hV (G.obj B) rfl
    let fixes' (B : QuasicoherentSheaf u'.U) := isChartFlatModuleModel F hF hStk site hX u' B
      v d₀ D'.rEt D'.rFl D'.vA D'.square D'.eEt D'.eFl hV' (G'.obj B) rfl
    ∀ (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj I.val ≅
          schemeEtaleZariskiModulePresheaf u.U (T.obj (Y.obj M)))
      (t' : uliftModulePresheaf.{1} u'.U.ringCatSheaf.obj I'.val ≅
          schemeEtaleZariskiModulePresheaf u'.U (T₂.obj (Y'.obj N)))
      (z : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj H.obj.val ≅
          schemeEtaleZariskiModulePresheaf u.U (T.obj (Y.obj H)))
      (z' : uliftModulePresheaf.{1} u'.U.ringCatSheaf.obj H'.obj.val ≅
          schemeEtaleZariskiModulePresheaf u'.U (T₂.obj (Y'.obj H'))),
    (∃ b, fixes M b ∧ HEq t.hom (conormalLift (i := u.i) ≫ b.hom)) →
    (∃ b, fixes' N b ∧ HEq t'.hom (conormalLift (i := u'.i) ≫ b.hom)) →
    (∃ b, fixes H b ∧ HEq z b) → (∃ b, fixes' H' b ∧ HEq z' b) →
    ∀ (m : L.obj (G.obj M) ⟶ G'.obj N) (n : L.obj (G.obj H) ⟶ G'.obj H'),
    @chartFlatSectionChange Base F (fun T => hF (op T)) site q q' g u.U u'.U f M N d _ m →
    @chartFlatSectionChange Base F (fun T => hF (op T)) site q q' g u.U u'.U f H H' dG _ n →
    let BCI := chartSliceModuleDirectImageBaseChangeIso v a g c c' D D' hn
    ∀ (β : P₀.obj (Y.obj M) ⟶ Y'.obj N) (γ : P₀.obj (Y.obj H) ⟶ Y'.obj H'),
    β = BCI.inv.app (G.obj M) ≫ (Sheaf.moduleDirectImage D'.vA).map m →
    γ = BCI.inv.app (G.obj H) ≫ (Sheaf.moduleDirectImage D'.vA).map n →
    let δ := (Scheme.Modules.pullback f).map u.i.conormalObjIsoPullbackKer.inv ≫
      d ≫ u'.i.conormalObjIsoPullbackKer.hom
    let adj := Sheaf.modulePullbackDirectImageAdjunction.{1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM u.U) (SDM u'.U))
    (∀ (W : u.U.Opens) (x : Γ(I, W)),
      t'.hom.app (op (f ⁻¹ᵁ W)) (ULift.up (δ.app _ (f.pullbackSections _ W x))) =
        chartMateSection f (adj.homEquiv _ _ (α.hom.app (Y.obj M) ≫ T₂.map β))
          W (t.hom.app (op W) (ULift.up x))) ∧
    (∀ (W : u.U.Opens) (x : H.obj.val.obj (op W)),
      z'.hom.app (op (f ⁻¹ᵁ W)) (ULift.up (dG.app _ (f.pullbackSections _ W x))) =
        chartMateSection f (adj.homEquiv _ _ (α.hom.app (Y.obj H) ≫ T₂.map γ))
          W (z.hom.app (op W) (ULift.up x))) := by
  refine fun v d₀ f cell h hV hV' hf c c' ic ic' D D' hn j hj e ac ha r₀ w H H' dG t t' z z' ht ht' hz hz' m n hm hn' β γ hβ hγ => ?_
  have h₁ := @chartFlatModuleModel_slice Base F hF hStk site hX S p u u' v d₀ f cell h hV hV' hf c c' ic ic' D D' hn
  have := u.isClosedImmersion
  have := u'.isClosedImmersion
  refine ⟨?_, ?_⟩
  · exact chartOver_mate_left hX u u' f cell h j hj e ac ha _ _ β _ rfl r₀ w t t' ht ht' hβ
      (h₁ u.i.conormal u'.i.conormal (conormalSquareMap w) m hm)
  · exact chartOver_mate_right hX u u' f cell h j hj e ac ha _ _ γ _ rfl dG z z' hz hz' hγ
      (h₁ H H' dG n hn')

end HodgeAtoms.Stack.CotangentLocal
