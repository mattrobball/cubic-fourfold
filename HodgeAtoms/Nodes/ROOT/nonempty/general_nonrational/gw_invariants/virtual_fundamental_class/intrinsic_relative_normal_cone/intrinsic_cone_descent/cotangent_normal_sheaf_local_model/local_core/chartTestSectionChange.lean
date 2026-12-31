module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.recoverChartSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatSectionTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatTestChange
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The base change of a flat coefficient morphism transports sections
which represent a native section and its pullback at compatible tests. -/
theorem chartTestSection_change {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} [HasWeakSheafify J (Type 1)] (R : Sheaf J CommRingCat.{1})
    {Z Z' : C} (a : Z' ⟶ Z) {q q' : AsSmall.{1} F.CoGrothendieck} (g : q' ⟶ q)
    [HasWeakSheafify (J.over Z) AddCommGrpCat.{1}] [(J.over Z).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over Z') AddCommGrpCat.{1}] [(J.over Z').WEqualsLocallyBijective AddCommGrpCat.{1}]
    {V V' : Scheme.{0}} :
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let O := site.structureSheafAsSmall.{0,1,1}
    let r := flatSlice_vectorModuleRealization F site q
    let r' := flatSlice_vectorModuleRealization F site q'
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let pr := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q').base
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    ∀ (v : Sheaf.RingedToposMorphism R O)
      (hV : (down.obj q).base.left = V) (hV' : (down.obj q').base.left = V')
      (f : V' ⟶ V),
    (down.map g).base.left ≫ eqToHom hV = eqToHom hV' ≫ f →
    let G : QuasicoherentSheaf V ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hV ▸ r.choose_spec.choose
    let G' : QuasicoherentSheaf V' ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hV' ▸ r'.choose_spec.choose
    ∀ (c : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z)) ⟶
          (presheafToSheaf K (Type 1)).obj (yoneda.obj q))
      (c' : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj Z')) ⟶
          (presheafToSheaf K (Type 1)).obj (yoneda.obj q'))
    [IsIso c] [IsIso c'] (D : ChartSliceData R O v Z q c)
      (D' : ChartSliceData R O v Z' q' c')
      (hn : v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map a)) ≫ c =
        c' ≫ (presheafToSheaf K (Type 1)).map (yoneda.map g)),
    let L := SheafOfModules.overMap (ringCatSheaf O) g
    ∀ (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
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
    let pu := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    ∀ {B : Over Z} {B' : Over Z'} {T : Over q} {T' : Over q'}
      (k : (Over.map a).obj B' ⟶ B) (l : (Over.map g).obj T' ⟶ T)
      (b : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left)) ⟶
        (presheafToSheaf K (Type 1)).obj (yoneda.obj T.left))
      (b' : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B'.left)) ⟶
        (presheafToSheaf K (Type 1)).obj (yoneda.obj T'.left))
      (ρ : D.vA.geometric.L.obj ((presheafToSheaf (J.over Z) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj T))
      (ρ' : D'.vA.geometric.L.obj ((presheafToSheaf (J.over Z') (Type 1)).obj (yoneda.obj B')) ≅
        (presheafToSheaf (K.over q') (Type 1)).obj (yoneda.obj T')),
    isChartSliceRepresentableComparison Z q B T R O v D.rEt D.rFl D.vA D.square D.eEt D.eFl b ρ →
    isChartSliceRepresentableComparison Z' q' B' T' R O v D'.rEt D'.rFl D'.vA D'.square D'.eEt D'.eFl b' ρ' →
    v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map k.left)) ≫ b =
      b' ≫ (presheafToSheaf K (Type 1)).map (yoneda.map l.left) →
    ∀ (W : V.Opens) (o : IsOpenImmersion (pu.obj T).hom) (o' : IsOpenImmersion (pr.obj T').hom)
      (ra : HEq (pu.obj T).hom.opensRange W) (ra' : HEq (pr.obj T').hom.opensRange (f ⁻¹ᵁ W))
      (s : M.obj.val.obj (op W)) (x : Y.val.obj (op B)) (y : Y'.val.obj (op B')),
    (e.hom.app (hV.symm ▸ M)).app (op T)
      ((eqToHom (congrArg (fun L => L.val.obj (op T))
        (chartTransportModuleObj hV r.choose_spec.choose M)))
        (chartFlatModuleSection _ _ D.vA B T ρ (G.obj M) x)) =
      ULift.up (chartNativeFlatOpenSection hV (pu.obj T) M W o ra s) →
    (e'.hom.app (hV'.symm ▸ N)).app (op T')
      ((eqToHom (congrArg (fun L => L.val.obj (op T'))
        (chartTransportModuleObj hV' r'.choose_spec.choose N)))
        (chartFlatModuleSection _ _ D'.vA B' T' ρ' (G'.obj N) y)) =
      ULift.up (chartNativeFlatOpenSection hV' (pr.obj T') N (f ⁻¹ᵁ W) o' ra'
        (d.app _ (f.pullbackSections _ W s))) →
    let H := chartSliceModuleDirectImageBaseChangeIso v a g c c' D D' hn
    ((H.inv.app (G.obj M) ≫ (Sheaf.moduleDirectImage D'.vA).map m).val.app (op B'))
      (Y.val.map k.op x) = y := by
  intro O K r r' down pr e e' v hV hV' f hf G G' c c' _ _ D D' hn L M N d m hm Y Y' pu
  intro B B' T T' k l b b' ρ ρ' hr hr' hb W o o' ra ra' s x y hx hy H
  refine chartFlatSection_transport v a g c c' D D' hn k l b b' ρ ρ' hr hr' hb
    (G.obj M) (G'.obj N) m x y ?_
  exact chartFlatTest_change F site g hV hV' f hf M N d m hm T T' l W o o' ra ra' s _ _ hx hy

end HodgeAtoms.Stack.CotangentLocal
