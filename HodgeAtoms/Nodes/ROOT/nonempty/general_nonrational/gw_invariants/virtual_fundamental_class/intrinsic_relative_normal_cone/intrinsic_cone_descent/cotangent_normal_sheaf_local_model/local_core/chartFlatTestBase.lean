module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartNativeSectionChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartTransportModuleObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A flat coefficient map acting by pullback on each test acts on
represented open sections by the corresponding scheme module map. -/
theorem chartFlatTest_change_base
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let V := (down.obj U).base.left
    let V' := (down.obj U').base.left
    let f := (down.map g).base.left
    let pr := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U').base
    let r := flatSlice_vectorModuleRealization F site U
    let r' := flatSlice_vectorModuleRealization F site U'
    let G : QuasicoherentSheaf V ⥤ SheafOfModules.{1} (ringCatSheaf (T.over U)) :=
      r.choose_spec.choose
    let G' : QuasicoherentSheaf V' ⥤ SheafOfModules.{1} (ringCatSheaf (T.over U')) :=
      r'.choose_spec.choose
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    let p := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U).base
    let O := SheafOfModules.overMap (ringCatSheaf T) g
    ∀ (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (m : O.obj (G.obj M) ⟶ G'.obj N),
      (∀ (B : Over U') (x : (r.choose_spec.choose.obj M).val.obj (op ((Over.map g).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app N).app (op B) (m.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map d).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map g).base.left).inv.app M.obj).app ⊤
              (((e.hom.app M).app (op ((Over.map g).obj B)) x).down))) →
    ∀ (B : Over U) (B' : Over U') (k : (Over.map g).obj B' ⟶ B)
      (W : V.Opens) (o : IsOpenImmersion (p.obj B).hom) (o' : IsOpenImmersion (pr.obj B').hom)
      (a : HEq (p.obj B).hom.opensRange W) (a' : HEq (pr.obj B').hom.opensRange (f ⁻¹ᵁ W))
      (s : M.obj.val.obj (op W)) (x : (G.obj M).val.obj (op B)) (y : (G'.obj N).val.obj (op B')),
      (e.hom.app M).app (op B) x =
        ULift.up (chartNativeFlatOpenSection rfl (p.obj B) M W o a s) →
      (e'.hom.app N).app (op B') y =
        ULift.up (chartNativeFlatOpenSection rfl (pr.obj B') N (f ⁻¹ᵁ W) o' a'
          (d.app _ (f.pullbackSections M.obj W s))) →
      m.val.app (op B') ((G.obj M).val.map k.op x) = y := by
  intro T down V V' f pr r r' G G' e e' p O M N d m hm B B' k W o o' a a' s x y hx hy
  apply (ConcreteCategory.bijective_of_isIso ((e'.hom.app N).app (op B'))).1
  apply ULift.ext
  rw [hm, hy]
  have hn := NatTrans.naturality_apply (e.hom.app M) k.op x
  rw [hx] at hn
  exact (congrArg (fun z => ((Scheme.Modules.pullback (pr.obj B').hom).map d).app ⊤
    (((Scheme.Modules.pullbackComp (pr.obj B').hom (down.map g).base.left).inv.app M.obj).app ⊤ z))
    (congrArg ULift.down hn)).trans
      (chartNativeFlatOpenSection_change (down.map g).base.left (M := M) (N := N) (W := p.obj B) (W' := pr.obj B') (p.map k) d W o o' a a' s)

end HodgeAtoms.Stack.CotangentLocal
