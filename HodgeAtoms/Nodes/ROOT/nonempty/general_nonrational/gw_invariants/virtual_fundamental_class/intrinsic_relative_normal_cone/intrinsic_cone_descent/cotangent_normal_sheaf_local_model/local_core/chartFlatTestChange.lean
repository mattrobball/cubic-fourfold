module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatTestBase
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A flat coefficient map acting by pullback on each test acts on
represented open sections by the corresponding scheme module map. -/
theorem chartFlatTest_change
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    ∀ {V V' : Scheme.{0}} (hV : (down.obj U).base.left = V) (hV' : (down.obj U').base.left = V')
      (f : V' ⟶ V), (down.map g).base.left ≫ eqToHom hV = eqToHom hV' ≫ f →
    let pr := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U').base
    let r := flatSlice_vectorModuleRealization F site U
    let r' := flatSlice_vectorModuleRealization F site U'
    let G : QuasicoherentSheaf V ⥤ SheafOfModules.{1} (ringCatSheaf (T.over U)) :=
      hV ▸ r.choose_spec.choose
    let G' : QuasicoherentSheaf V' ⥤ SheafOfModules.{1} (ringCatSheaf (T.over U')) :=
      hV' ▸ r'.choose_spec.choose
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    let p := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U).base
    let O := SheafOfModules.overMap (ringCatSheaf T) g
    ∀ (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (m : O.obj (G.obj M) ⟶ G'.obj N),
    (∃ (E : QuasicoherentSheaf (down.obj U).base.left)
        (E' : QuasicoherentSheaf (down.obj U').base.left)
        (δ : (Scheme.Modules.pullback (down.map g).base.left).obj E.obj ⟶ E'.obj)
        (μ : O.obj (r.choose_spec.choose.obj E) ⟶ r'.choose_spec.choose.obj E'),
      HEq E M ∧ HEq E' N ∧ HEq δ d ∧ HEq μ m ∧
      ∀ (B : Over U') (x : (r.choose_spec.choose.obj E).val.obj (op ((Over.map g).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app E').app (op B) (μ.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map δ).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map g).base.left).inv.app E.obj).app ⊤
              (((e.hom.app E).app (op ((Over.map g).obj B)) x).down))) →
    ∀ (B : Over U) (B' : Over U') (k : (Over.map g).obj B' ⟶ B)
      (W : V.Opens) (o : IsOpenImmersion (p.obj B).hom) (o' : IsOpenImmersion (pr.obj B').hom)
      (a : HEq (p.obj B).hom.opensRange W) (a' : HEq (pr.obj B').hom.opensRange (f ⁻¹ᵁ W))
      (s : M.obj.val.obj (op W)) (x : (G.obj M).val.obj (op B)) (y : (G'.obj N).val.obj (op B')),
      (e.hom.app (hV.symm ▸ M)).app (op B)
        ((eqToHom (congrArg (fun L => L.val.obj (op B))
          (chartTransportModuleObj hV r.choose_spec.choose M))) x) =
        ULift.up (chartNativeFlatOpenSection hV (p.obj B) M W o a s) →
      (e'.hom.app (hV'.symm ▸ N)).app (op B')
        ((eqToHom (congrArg (fun L => L.val.obj (op B'))
          (chartTransportModuleObj hV' r'.choose_spec.choose N))) y) =
        ULift.up (chartNativeFlatOpenSection hV' (pr.obj B') N (f ⁻¹ᵁ W) o' a'
          (d.app _ (f.pullbackSections M.obj W s))) →
      m.val.app (op B') ((G.obj M).val.map k.op x) = y := by
  intro T down V V' hV hV' f hf
  subst V V'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  subst f
  intro pr r r' G G' e e' p O M N d m hm B B' k W o o' a a' s x y hx hy
  obtain ⟨E, E', δ, μ, hE, hE', hδ, hμ, hm⟩ := hm
  have he := eq_of_heq hE
  subst E
  have he := eq_of_heq hE'
  subst E'
  have he := eq_of_heq hδ
  subst δ
  have he := eq_of_heq hμ
  subst μ
  simp only [eqToHom_refl, ConcreteCategory.id_apply] at hx hy
  exact chartFlatTest_change_base F site g M N d m hm B B' k W o o' a a' s x y hx hy

end HodgeAtoms.Stack.CotangentLocal
