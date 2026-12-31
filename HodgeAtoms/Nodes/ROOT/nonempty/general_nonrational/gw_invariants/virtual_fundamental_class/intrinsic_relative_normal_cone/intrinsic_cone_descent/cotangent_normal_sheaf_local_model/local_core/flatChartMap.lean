module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartScalar

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A scheme module map from a pullback realizes a map of additive presheaves on flat slices
with the prescribed action on sections, including for nonfree modules. -/
theorem flatSliceChartAdditive
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    let _T := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let V := (down.obj U).base.left
    let V' := (down.obj U').base.left
    let f := (down.map g).base.left
    let p' := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U').base
    let r := flatSlice_vectorModuleRealization F site U
    let r' := flatSlice_vectorModuleRealization F site U'
    let G := r.choose_spec.choose
    let G' := r'.choose_spec.choose
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    ∀ (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj),
    ∃ μ : (Over.map g).op ⋙ (PresheafOfModules.toPresheaf _).obj (G.obj M).val ⟶
      (PresheafOfModules.toPresheaf _).obj (G'.obj N).val,
    ∀ (B : Over U') (x : (G.obj M).val.obj (op ((Over.map g).obj B))),
      let h := (p'.obj B).hom
      ((e'.hom.app N).app (op B) (μ.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map d).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app M.obj).app ⊤
            (((e.hom.app M).app (op ((Over.map g).obj B)) x).down)) := by
  intro T down V V' f p' r r' G G' e e' M N d
  let τ := (Scheme.Modules.bigPresheafPullbackIso f M.obj).hom ≫
    (Scheme.bigPresheafFunctor V').map d
  let ν₁ := Functor.whiskerLeft (Over.map g).op (e.hom.app M)
  let ν := ν₁ ≫
    Functor.whiskerRight (Functor.whiskerLeft p'.op
      ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf V').obj).map τ))
      AddCommGrpCat.uliftFunctor.{1,0} ≫ e'.inv.app N
  have hv (B : Over U') (x : (G.obj M).val.obj (op ((Over.map g).obj B))) :
      ((e'.hom.app N).app (op B) (ν.app (op B) x)).down =
        ((Scheme.Modules.pullback (p'.obj B).hom).map d).app ⊤
          (((Scheme.Modules.pullbackComp (p'.obj B).hom f).inv.app M.obj).app ⊤
            (((e.hom.app M).app (op ((Over.map g).obj B)) x).down)) := by
    have he := ConcreteCategory.congr_hom ((e'.app N).inv_hom_id_app (op B))
      (ULift.up (τ.app (op (p'.obj B))
        (((e.hom.app M).app (op ((Over.map g).obj B)) x).down)))
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at he
    refine (congrArg ULift.down he).trans ?_
    exact congrArg (fun z => ((Scheme.Modules.pullback (p'.obj B).hom).map d).app ⊤ z)
      (Scheme.Modules.bigPresheafPullbackIso_hom_app_apply f M.obj (p'.obj B) _)
  exact ⟨ν, hv⟩

set_option backward.isDefEq.respectTransparency false in
/-- A scheme module map from a pullback realizes a linear map on flat slices
with the prescribed action on sections, including for nonfree modules. -/
theorem flatSliceChartMap
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{0,1,1}
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let V := (down.obj U).base.left
    let V' := (down.obj U').base.left
    let f := (down.map g).base.left
    let p' := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj U').base
    let r := flatSlice_vectorModuleRealization F site U
    let r' := flatSlice_vectorModuleRealization F site U'
    let G := r.choose_spec.choose
    let G' := r'.choose_spec.choose
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    ∀ (M : QuasicoherentSheaf V) (N : QuasicoherentSheaf V')
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj),
    ∃ μ : (SheafOfModules.overMap (ringCatSheaf T) g).obj (G.obj M) ⟶ G'.obj N,
    ∀ (B : Over U') (x : (G.obj M).val.obj (op ((Over.map g).obj B))),
      let h := (p'.obj B).hom
      ((e'.hom.app N).app (op B) (μ.val.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map d).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app M.obj).app ⊤
            (((e.hom.app M).app (op ((Over.map g).obj B)) x).down)) := by
  intro T down V V' f p' r r' G G' e e' M N d
  obtain ⟨ν, hv⟩ := flatSliceChartAdditive F site g M N d
  have hscalar := flatSliceChartScalar F site g
  refine ⟨⟨PresheafOfModules.homMk ν ?_⟩, hv⟩
  rintro ⟨B⟩ a x
  apply (ConcreteCategory.bijective_of_isIso ((e'.hom.app N).app (op B))).1
  apply ULift.ext
  refine (hv B (a • x)).trans ?_
  erw [r'.choose_spec.choose_spec.2.choose_spec N (op B) a (ν.app (op B) x)]
  rw [r.choose_spec.choose_spec.2.choose_spec M (op ((Over.map g).obj B)) a x]
  dsimp only
  rw [hv, hscalar]
  erw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]

end HodgeAtoms.Stack
