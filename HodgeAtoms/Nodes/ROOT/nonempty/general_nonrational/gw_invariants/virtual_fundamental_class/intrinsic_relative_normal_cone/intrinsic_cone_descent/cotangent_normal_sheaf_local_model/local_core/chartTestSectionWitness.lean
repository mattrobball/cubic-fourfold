module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartTestSectionChange
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A pair of normalized open-test witnesses identifies both values
of the coefficient transition at once. -/
theorem chartTestSection_witness {Base : Scheme.{0}}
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
        (presheafToSheaf K (Type 1)).obj (yoneda.obj T'.left)),
    v.geometric.L.map ((presheafToSheaf J (Type 1)).map (yoneda.map k.left)) ≫ b =
      b' ≫ (presheafToSheaf K (Type 1)).map (yoneda.map l.left) →
    ∀ (W : V.Opens) (s : M.obj.val.obj (op W))
      (x : M.obj.val.obj (op W) → Y.val.obj (op B))
      (y : N.obj.val.obj (op (f ⁻¹ᵁ W)) → Y'.val.obj (op B')),
    (∃ (ρ : D.vA.geometric.L.obj ((presheafToSheaf (J.over Z) (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over q) (Type 1)).obj (yoneda.obj T))
      (o : IsOpenImmersion (pu.obj T).hom) (ra : HEq (pu.obj T).hom.opensRange W),
    isChartSliceRepresentableComparison Z q B T R O v D.rEt D.rFl D.vA D.square D.eEt D.eFl b ρ ∧
    ∀ z : M.obj.val.obj (op W),
    (e.hom.app (hV.symm ▸ M)).app (op T)
      ((eqToHom (congrArg (fun L => L.val.obj (op T))
        (chartTransportModuleObj hV r.choose_spec.choose M)))
        (chartFlatModuleSection _ _ D.vA B T ρ (G.obj M) (x z))) =
      ULift.up (chartNativeFlatOpenSection hV (pu.obj T) M W o ra z)) →
    (∃ (ρ' : D'.vA.geometric.L.obj ((presheafToSheaf (J.over Z') (Type 1)).obj (yoneda.obj B')) ≅
        (presheafToSheaf (K.over q') (Type 1)).obj (yoneda.obj T'))
      (o' : IsOpenImmersion (pr.obj T').hom) (ra' : HEq (pr.obj T').hom.opensRange (f ⁻¹ᵁ W)),
    isChartSliceRepresentableComparison Z' q' B' T' R O v D'.rEt D'.rFl D'.vA D'.square D'.eEt D'.eFl b' ρ' ∧
    ∀ z : N.obj.val.obj (op (f ⁻¹ᵁ W)),
    (e'.hom.app (hV'.symm ▸ N)).app (op T')
      ((eqToHom (congrArg (fun L => L.val.obj (op T'))
        (chartTransportModuleObj hV' r'.choose_spec.choose N)))
        (chartFlatModuleSection _ _ D'.vA B' T' ρ' (G'.obj N) (y z))) =
      ULift.up (chartNativeFlatOpenSection hV' (pr.obj T') N (f ⁻¹ᵁ W) o' ra' z)) →
    let H := chartSliceModuleDirectImageBaseChangeIso v a g c c' D D' hn
    ((H.inv.app (G.obj M) ≫ (Sheaf.moduleDirectImage D'.vA).map m).val.app (op B'))
      (Y.val.map k.op (x s)) = y (d.app _ (f.pullbackSections _ W s)) := by
  intro O K r r' down pr e e' v hV hV' f hf G G' c c' _ _ D D' hn L M N d m hm Y Y' pu
  intro B B' T T' k l b b' hb W s x y hx hy H
  refine hx.elim fun ρ h => h.elim fun o h => h.elim fun ra h => ?_
  refine hy.elim fun ρ' h' => h'.elim fun o' h' => h'.elim fun ra' h' => ?_
  exact chartTestSection_change F site R a g v hV hV' f hf c c' D D' hn M N d m hm
    k l b b' ρ ρ' h.1 h'.1 hb W o o' ra ra' s (x s) (y (d.app _ (f.pullbackSections _ W s)))
    (h.2 s) (h'.2 _)

end HodgeAtoms.Stack.CotangentLocal
