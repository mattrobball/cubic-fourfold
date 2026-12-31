module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartTranspose.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalClosed MonoidalCategory

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
/-- A chart transition on the two spectra transposes both pairings
for a commuting square of module presentations on the flat site. -/
theorem flatSliceChartSquarePairing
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
    let G := r.choose_spec.choose
    let G' := r'.choose_spec.choose
    let e := r.choose_spec.choose_spec.2.choose
    let e' := r'.choose_spec.choose_spec.2.choose
    ∀ {M H : QuasicoherentSheaf V} {N K : QuasicoherentSheaf V'}
      (u : M ⟶ H) (v : N ⟶ K)
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (k : (Scheme.Modules.pullback f).obj H.obj ⟶ K.obj),
      (Scheme.Modules.pullback f).map u.hom ≫ k = d ≫ v.hom →
    let a := Arrow.mk (G.map u)
    let b := Arrow.mk (G'.map v)
    let O := SheafOfModules.overMap (ringCatSheaf T) g
    ∀ (p : (normalSheafChartTests F U rfl).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj M))).obj ⋙ forget AddCommGrpCat.{1})
      (p' : (normalSheafChartTests F U' rfl).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj N))).obj ⋙ forget AddCommGrpCat.{1})
      (q : (normalSheafChartTests F U rfl).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj H))).obj ⋙ forget AddCommGrpCat.{1})
      (q' : (normalSheafChartTests F U' rfl).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op K)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj K))).obj ⋙ forget AddCommGrpCat.{1})
      (l : (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj K)) ⟶
        ((down.inducedTopology site.siteTopology).overMapPullback AddCommGrpCat.{1} g).obj
          ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj H))))
      (r₀ : (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj N)) ⟶
        ((down.inducedTopology site.siteTopology).overMapPullback AddCommGrpCat.{1} g).obj
          ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj M)))),
    isChartFlatDualPointIdentification F site U rfl M (fun B x => p.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' rfl N (fun B x => p'.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U rfl H (fun B x => q.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' rfl K (fun B x => q'.hom.app (op B) (ULift.up x)) →
    (∀ (B : Over U') (x : (normalSheafChartTests F U' rfl).obj B ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X)
      (y : (normalSheafChartTests F U rfl).obj ((Over.map g).obj B) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X),
    y.left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj M ⟶ N from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app M ≫ d⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f M).left →
      r₀.hom.app (op B) (p'.hom.app (op B) (ULift.up x)) =
        p.hom.app (op ((Over.map g).obj B)) (ULift.up y)) →
    (∀ (B : Over U') (x : (normalSheafChartTests F U' rfl).obj B ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V').obj (op K)).X)
      (y : (normalSheafChartTests F U rfl).obj ((Over.map g).obj B) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H)).X),
    y.left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj H ⟶ K from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app H ≫ k⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f H).left →
      l.hom.app (op B) (q'.hom.app (op B) (ULift.up x)) =
        q.hom.app (op ((Over.map g).obj B)) (ULift.up y)) →
      ∃ s : O.mapArrow.obj a ⟶ b,
    (∀ (B : Over U') (x : (G.obj M).val.obj (op ((Over.map g).obj B))),
      let h := (pr.obj B).hom
      ((e'.hom.app N).app (op B) (s.left.val.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map d).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app M.obj).app ⊤
            (((e.hom.app M).app (op ((Over.map g).obj B)) x).down))) ∧
    (∀ (B : Over U') (x : (G.obj H).val.obj (op ((Over.map g).obj B))),
      let h := (pr.obj B).hom
      ((e'.hom.app K).app (op B) (s.right.val.app (op B) x)).down =
        ((Scheme.Modules.pullback h).map k).app ⊤
          (((Scheme.Modules.pullbackComp h f).inv.app H.obj).app ⊤
            (((e.hom.app H).app (op ((Over.map g).obj B)) x).down))) ∧
    (∀ (B : Over U') (ξ : (SheafOfModules.dual.{1} (G'.obj K)).val.obj (op B))
      (z : (G.obj H).val.obj (op ((Over.map g).obj B))),
      evaluateSheafDualSection (T.over U) (G.obj H) ((Over.map g).obj B) z (l.hom.app (op B) ξ) =
      evaluateSheafDualSection (T.over U') (G'.obj K) B (s.right.val.app (op B) z) ξ) ∧
    (∀ (B : Over U') (ξ : (SheafOfModules.dual.{1} (G'.obj N)).val.obj (op B))
      (z : (G.obj M).val.obj (op ((Over.map g).obj B))),
      evaluateSheafDualSection (T.over U) (G.obj M) ((Over.map g).obj B) z (r₀.hom.app (op B) ξ) =
      evaluateSheafDualSection (T.over U') (G'.obj N) B (s.left.val.app (op B) z) ξ) := by
  intro T down V V' f pr r r' G G' e e' M H N K u v d k comm a b O p p' q q' l r₀ hp hp' hq hq' hr hl
  obtain ⟨μ, hμ⟩ := flatSliceChartMap F site g M N d
  obtain ⟨ν, hν⟩ := flatSliceChartMap F site g H K k
  have hw := flatSliceChartMap_square F site g u v d k comm μ ν hμ hν
  let s : O.mapArrow.obj a ⟶ b := Arrow.homMk μ ν hw.symm
  refine ⟨s, hμ, hν, ?_⟩
  have left := flatSliceChartTranspose F site g H K k ν hν q q' l hq hq' hl
  have right := flatSliceChartTranspose F site g M N d μ hμ p p' r₀ hp hp' hr
  exact ⟨left, right⟩

end HodgeAtoms.Stack
