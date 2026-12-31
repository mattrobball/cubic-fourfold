module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartMap

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Realization on the big flat site preserves squares of module maps
from pullbacks whose action on sections is the pullback formula. -/
theorem flatSliceChartMap_square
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
    ∀ {M H : QuasicoherentSheaf V} {N K : QuasicoherentSheaf V'}
      (u : M ⟶ H) (v : N ⟶ K)
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (k : (Scheme.Modules.pullback f).obj H.obj ⟶ K.obj),
      (Scheme.Modules.pullback f).map u.hom ≫ k = d ≫ v.hom →
    ∀ (μ : (SheafOfModules.overMap (ringCatSheaf T) g).obj (G.obj M) ⟶ G'.obj N)
      (ν : (SheafOfModules.overMap (ringCatSheaf T) g).obj (G.obj H) ⟶ G'.obj K),
    (∀ (B : Over U') (x : (G.obj M).val.obj (op ((Over.map g).obj B))),
      let h := (p'.obj B).hom
      ((e'.hom.app N).app (op B) (μ.val.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map d).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app M.obj).app ⊤
            (((e.hom.app M).app (op ((Over.map g).obj B)) x).down))) →
    (∀ (B : Over U') (x : (G.obj H).val.obj (op ((Over.map g).obj B))),
      let h := (p'.obj B).hom
      ((e'.hom.app K).app (op B) (ν.val.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map k).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app H.obj).app ⊤
            (((e.hom.app H).app (op ((Over.map g).obj B)) x).down))) →
      (SheafOfModules.overMap (ringCatSheaf T) g).map (G.map u) ≫ ν = μ ≫ G'.map v := by
  intro T down V V' f p' r r' G G' e e' M H N K u v d k comm μ ν hμ hν
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  rintro ⟨B⟩
  ext x
  let C := (Over.map g).obj B
  let h := (p'.obj B).hom
  apply (ConcreteCategory.bijective_of_isIso ((e'.hom.app K).app (op B))).1
  apply ULift.ext
  have hu : ((e.hom.app H).app (op C) ((G.map u).val.app (op C) x)).down =
      ((Scheme.Modules.pullback (h ≫ f)).map u.hom).app ⊤ (((e.hom.app M).app (op C) x).down) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality u) (op C)) x)
  have hv : ((e'.hom.app K).app (op B) ((G'.map v).val.app (op B) (μ.val.app (op B) x))).down =
      ((Scheme.Modules.pullback h).map v.hom).app ⊤ (((e'.hom.app N).app (op B) (μ.val.app (op B) x)).down) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (e'.hom.naturality v) (op B)) _)
  refine (hν B ((G.map u).val.app (op C) x)).trans (Eq.trans ?_ hv.symm)
  dsimp only
  erw [hu, hμ]
  have a := (Scheme.Modules.pullbackComp h f).inv.naturality u.hom
  have b := congrArg (Scheme.Modules.pullback h).map comm
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at b
  have c := congrArg (fun t => t ≫ (Scheme.Modules.pullback h).map k) a
  dsimp only [CategoryTheory.Functor.comp_map] at c
  rw [Category.assoc, Category.assoc, b] at c
  exact congrArg (fun t => t.app ⊤ (((e.hom.app M).app (op C) x).down)) c

end HodgeAtoms.Stack
