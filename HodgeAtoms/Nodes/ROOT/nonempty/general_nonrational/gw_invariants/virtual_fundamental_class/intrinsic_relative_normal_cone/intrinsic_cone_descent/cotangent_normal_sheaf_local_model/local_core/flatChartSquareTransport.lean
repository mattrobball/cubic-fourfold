module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartSquarePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatChartTranspose.api

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalClosed MonoidalCategory

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
/-- The flat realization and its transpose for charts whose underlying
schemes are identified with the bases of objects on the flat site. -/
theorem flatSliceChartSquareTransport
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
    ∀ {M H : QuasicoherentSheaf V} {N K : QuasicoherentSheaf V'}
      (u : M ⟶ H) (v : N ⟶ K)
      (d : (Scheme.Modules.pullback f).obj M.obj ⟶ N.obj)
      (k : (Scheme.Modules.pullback f).obj H.obj ⟶ K.obj),
      (Scheme.Modules.pullback f).map u.hom ≫ k = d ≫ v.hom →
    let a := Arrow.mk (G.map u)
    let b := Arrow.mk (G'.map v)
    let O := SheafOfModules.overMap (ringCatSheaf T) g
    ∀ (p : (normalSheafChartTests F U hV).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj M))).obj ⋙ forget AddCommGrpCat.{1})
      (p' : (normalSheafChartTests F U' hV').op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj N))).obj ⋙ forget AddCommGrpCat.{1})
      (q : (normalSheafChartTests F U hV).op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj H))).obj ⋙ forget AddCommGrpCat.{1})
      (q' : (normalSheafChartTests F U' hV').op ⋙
          yoneda.obj ((relativeSpecSymmetricAlgebraAddGrp V').obj (op K)).X ⋙ uliftFunctor.{1,0} ≅
        ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj K))).obj ⋙ forget AddCommGrpCat.{1})
      (l : (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj K)) ⟶
        ((down.inducedTopology site.siteTopology).overMapPullback AddCommGrpCat.{1} g).obj
          ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj H))))
      (r₀ : (SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U'))).obj (SheafOfModules.dual.{1} (G'.obj N)) ⟶
        ((down.inducedTopology site.siteTopology).overMapPullback AddCommGrpCat.{1} g).obj
          ((SheafOfModules.toSheaf.{1} (ringCatSheaf (T.over U))).obj (SheafOfModules.dual.{1} (G.obj M)))),
    isChartFlatDualPointIdentification F site U hV M (fun B x => p.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' hV' N (fun B x => p'.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U hV H (fun B x => q.hom.app (op B) (ULift.up x)) →
    isChartFlatDualPointIdentification F site U' hV' K (fun B x => q'.hom.app (op B) (ULift.up x)) →
    (∀ (B : Over U') (x : (normalSheafChartTests F U' hV').obj B ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V').obj (op N)).X)
      (y : (normalSheafChartTests F U hV).obj ((Over.map g).obj B) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op M)).X),
    y.left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj M ⟶ N from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app M ≫ d⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f M).left →
      r₀.hom.app (op B) (p'.hom.app (op B) (ULift.up x)) =
        p.hom.app (op ((Over.map g).obj B)) (ULift.up y)) →
    (∀ (B : Over U') (x : (normalSheafChartTests F U' hV').obj B ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V').obj (op K)).X)
      (y : (normalSheafChartTests F U hV).obj ((Over.map g).obj B) ⟶
        ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H)).X),
    y.left = x.left ≫
      ((relativeSpecSymmetricAlgebraAddGrp V').map
        (Quiver.Hom.op (show (QuasicoherentSheaf.pullback f).obj H ⟶ K from
          ⟨(QuasicoherentSheaf.pullbackCompιIso f).hom.app H ≫ k⟩))).hom.hom.left ≫
      (relativeSpecSymmetricAlgebraPullbackFst f H).left →
      l.hom.app (op B) (q'.hom.app (op B) (ULift.up x)) =
        q.hom.app (op ((Over.map g).obj B)) (ULift.up y)) →
      ∃ s : O.mapArrow.obj a ⟶ b,
    (∃ (E : QuasicoherentSheaf (down.obj U).base.left)
        (E' : QuasicoherentSheaf (down.obj U').base.left)
        (δ : (Scheme.Modules.pullback (down.map g).base.left).obj E.obj ⟶ E'.obj)
        (μ : O.obj (r.choose_spec.choose.obj E) ⟶ r'.choose_spec.choose.obj E'),
      HEq E M ∧ HEq E' N ∧ HEq δ d ∧ HEq μ s.left ∧
      ∀ (B : Over U') (x : (r.choose_spec.choose.obj E).val.obj (op ((Over.map g).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app E').app (op B) (μ.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map δ).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map g).base.left).inv.app E.obj).app ⊤
              (((e.hom.app E).app (op ((Over.map g).obj B)) x).down))) ∧
    (∃ (E : QuasicoherentSheaf (down.obj U).base.left)
        (E' : QuasicoherentSheaf (down.obj U').base.left)
        (δ : (Scheme.Modules.pullback (down.map g).base.left).obj E.obj ⟶ E'.obj)
        (μ : O.obj (r.choose_spec.choose.obj E) ⟶ r'.choose_spec.choose.obj E'),
      HEq E H ∧ HEq E' K ∧ HEq δ k ∧ HEq μ s.right ∧
      ∀ (B : Over U') (x : (r.choose_spec.choose.obj E).val.obj (op ((Over.map g).obj B))),
        let h := (pr.obj B).hom
        ((e'.hom.app E').app (op B) (μ.val.app (op B) x)).down =
          ((Scheme.Modules.pullback h).map δ).app ⊤
            (((Scheme.Modules.pullbackComp h (down.map g).base.left).inv.app E.obj).app ⊤
              (((e.hom.app E).app (op ((Over.map g).obj B)) x).down))) ∧
    (∀ (B : Over U') (ξ : (SheafOfModules.dual.{1} (G'.obj K)).val.obj (op B))
      (z : (G.obj H).val.obj (op ((Over.map g).obj B))),
      evaluateSheafDualSection (T.over U) (G.obj H) ((Over.map g).obj B) z (l.hom.app (op B) ξ) =
      evaluateSheafDualSection (T.over U') (G'.obj K) B (s.right.val.app (op B) z) ξ) ∧
    (∀ (B : Over U') (ξ : (SheafOfModules.dual.{1} (G'.obj N)).val.obj (op B))
      (z : (G.obj M).val.obj (op ((Over.map g).obj B))),
      evaluateSheafDualSection (T.over U) (G.obj M) ((Over.map g).obj B) z (r₀.hom.app (op B) ξ) =
      evaluateSheafDualSection (T.over U') (G'.obj N) B (s.left.val.app (op B) z) ξ) := by
  intro T down V V' hV hV' f hf
  subst V V'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  subst f
  intro pr r r' G G' e e' M H N K u v d k comm a b O p p' q q' l r₀ hp hp' hq hq' hr hl
  obtain ⟨s, h₁, h₂, hs⟩ := flatSliceChartSquarePairing F site g u v d k comm
    p p' q q' l r₀ hp hp' hq hq' hr hl
  exact ⟨s, ⟨M, N, d, s.left, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, h₁⟩,
    ⟨H, K, k, s.right, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, h₂⟩, hs⟩

end HodgeAtoms.Stack
