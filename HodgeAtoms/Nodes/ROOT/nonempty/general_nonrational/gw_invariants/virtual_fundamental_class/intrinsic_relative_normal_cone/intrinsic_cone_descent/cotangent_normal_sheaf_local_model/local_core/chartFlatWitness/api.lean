module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatComparisonMatesArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatWitness
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatWitness
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

attribute [local irreducible] schemeEtaleZariskiModulePresheaf Sheaf.moduleDirectImage

attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option cleanup.letToHave false in
/-- For a morphism between the restricted two-term complexes, the two
components of the induced scheme arrow have the prescribed section mates. -/
theorem chartFlatComparison_mates_over {Base : Scheme.{0}}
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
    ∀ (g : q' ⟶ q), g = qb.map (X := Z') (Y := Z) (InducedCategory.homMk a) →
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
    ∀ (Φ : SheafOfModules.{1} (ringCatSheaf (O.over q)) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over U)))
      (Ψ : SheafOfModules.{1} (ringCatSheaf (O.over q')) ⥤ SheafOfModules.{1} (ringCatSheaf (RX.over V))),
    Φ = Sheaf.moduleDirectImage D.vA → Ψ = Sheaf.moduleDirectImage D'.vA →
    let Y := G ⋙ Φ
    let Y' := G' ⋙ Ψ
    ∀ {l : SheafOfModules.{1} (ringCatSheaf (RX.over U))}
      {l' : SheafOfModules.{1} (ringCatSheaf (RX.over V))}
      {r : SheafOfModules.{1} (ringCatSheaf (RX.over U))}
      {r' : SheafOfModules.{1} (ringCatSheaf (RX.over V))}
      (bl : P₀.obj l ⟶ l') (br : P₀.obj r ⟶ r'),
    l = Y.obj M → l' = Y'.obj N → r = Y.obj H → r' = Y'.obj H' →
    ∀ (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj I.val ≅
          schemeEtaleZariskiModulePresheaf u.U (T.obj l))
      (t' : uliftModulePresheaf.{1} u'.U.ringCatSheaf.obj I'.val ≅
          schemeEtaleZariskiModulePresheaf u'.U (T₂.obj l'))
      (z : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj H.obj.val ≅
          schemeEtaleZariskiModulePresheaf u.U (T.obj r))
      (z' : uliftModulePresheaf.{1} u'.U.ringCatSheaf.obj H'.obj.val ≅
          schemeEtaleZariskiModulePresheaf u'.U (T₂.obj r')),
    chartFlatConormalWitness F hF hStk site hX u v d₀ c D hV l t →
    chartFlatConormalWitness F hF hStk site hX u' v d₀ c' D' hV' l' t' →
    chartFlatSmoothWitness F hF hStk site hX u v d₀ c D hV H r z →
    chartFlatSmoothWitness F hF hStk site hX u' v d₀ c' D' hV' H' r' z' →
    ∀ (m : L.obj (G.obj M) ⟶ G'.obj N) (n : L.obj (G.obj H) ⟶ G'.obj H'),
    @chartFlatSectionChange Base F (fun T => hF (op T)) site q q' g u.U u'.U f M N d _ m →
    @chartFlatSectionChange Base F (fun T => hF (op T)) site q q' g u.U u'.U f H H' dG _ n →
    let BCI := chartSliceModuleDirectImageBaseChangeIso v a g c c' D D' hn
    ∀ (B : L ⋙ Ψ ≅ Φ ⋙ P₀), HEq B BCI →
    HEq bl (B.inv.app (G.obj M) ≫ Ψ.map m) →
    HEq br (B.inv.app (G.obj H) ≫ Ψ.map n) →
    ∀ (kl : P₁.obj (T.obj l) ⟶ T₂.obj l')
      (kr : P₁.obj (T.obj r) ⟶ T₂.obj r'),
    kl = chartOverComponent α l bl →
    kr = chartOverComponent α r br →
    let δ := (Scheme.Modules.pullback f).map u.i.conormalObjIsoPullbackKer.inv ≫
      d ≫ u'.i.conormalObjIsoPullbackKer.hom
    let adj := Sheaf.modulePullbackDirectImageAdjunction.{1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM u.U) (SDM u'.U))
    (∀ (W : u.U.Opens) (x : Γ(I, W)),
      t'.hom.app (op (f ⁻¹ᵁ W)) (ULift.up (δ.app _ (f.pullbackSections _ W x))) =
        chartMateSection f (adj.homEquiv _ _ kl)
          W (t.hom.app (op W) (ULift.up x))) ∧
    (∀ (W : u.U.Opens) (x : H.obj.val.obj (op W)),
      z'.hom.app (op (f ⁻¹ᵁ W)) (ULift.up (dG.app _ (f.pullbackSections _ W x))) =
        chartMateSection f (adj.homEquiv _ _ kr)
          W (z.hom.app (op W) (ULift.up x))) := by
  refine fun v d₀ f cell h hV hV' g hg => ?_
  subst g
  refine fun hf c c' ic ic' D D' hn j hj e ac ha r₀ w H H' dG Φ Ψ hΦ hΨ => ?_
  subst Φ Ψ
  refine fun {l l' r r'} bl br hl hl' hr hr' => ?_
  subst l l' r r'
  refine fun t t' z z' ht ht' hz hz' m n hm hn' B hB => ?_
  have eb := eq_of_heq hB
  subst B
  refine fun hbl hbr kl kr hkl hkr => ?_
  subst kl kr
  unfold chartFlatConormalWitness at ht ht'
  unfold chartFlatSmoothWitness at hz hz'
  have el := eq_of_heq hbl
  have er := eq_of_heq hbr
  subst bl br
  exact @chartFlatComparison_mates_arrow Base F hF hStk site hX S p u u'
    v d₀ f cell h hV hV' hf c c' ic ic' D D' hn j hj e ac ha r₀ w H H' dG
    t t' z z' ht ht' hz hz' m n hm hn'
end HodgeAtoms.Stack.CotangentLocal
