module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification.slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_slice_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p_facts

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open AlgebraicGeometry.Scheme.Modules in
set_option backward.isDefEq.respectTransparency false in
/-- Transport a module functional to the sheaf slice, retaining its component
formula on every arrow into the given test. -/
@[blueprint "HodgeAtoms.Stack.chartFunctionalOnOver"]
theorem chartFunctionalOnOver {U : Scheme.{0}} {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (p : C ⥤ Over U) [p.IsEquivalence]
    (R : Sheaf J CommRingCat.{1}) (M : SheafOfModules.{1} (ringCatSheaf R))
    (N : U.Modules) (V : C)
    (r : ∀ X, (ringCatSheaf R).obj.obj (op X) ≃+* Γ((p.obj X).left, ⊤))
    (a : ∀ X, M.val.obj (op X) ≃+ Γ((pullback (p.obj X).hom).obj N, ⊤))
    (hr : ∀ {X Y} (f : X ⟶ Y) c,
      r X ((ringCatSheaf R).obj.map f.op c) = (p.map f).left.appTop (r Y c))
    (ha : ∀ {X Y} (f : X ⟶ Y) x,
      a X (M.val.map f.op x) = bigSectionsRestrict N (p.map f) (a Y x))
    (sa : ∀ X c x, a X (c • x) = r X c • a X x) :
    let g := (p.obj V).hom ≫ 𝟙 U
    let O := 𝟙_ (SheafOfModules.{1} (ringCatSheaf R))
    ∃ e : ((pullback g).obj N ⟶ 𝟙_ (p.obj V).left.Modules) ≃ (M.over V ⟶ O.over V),
    ∀ ℓ (W : C) (f : W ⟶ V) (s : M.val.obj (op W)),
      let h := (p.map f).left
      let hw : h ≫ g = (p.obj W).hom := by
        change (p.map f).left ≫ ((p.obj V).hom ≫ 𝟙 _) = _
        rw [Category.comp_id, Over.w]
      r W ((e ℓ).val.app (op (Over.mk f)) s) =
        ((pullbackCongr hw.symm).hom.app N ≫ (pullbackComp h g).inv.app N ≫
          (pullback h).map ℓ ≫ (pullbackObjUnitIso h).hom).val.app (op ⊤) (a W s) := by
  intro g O
  let T := Over.post (X := V) p ⋙ Over.iteratedSliceForward (p.obj V)
  have hT : T.IsEquivalence :=
    ((Over.post (X := V) p).asEquivalence.trans (Over.iteratedSliceEquiv (p.obj V))).isEquivalence_functor
  let h (W : Over V) := (p.obj W.left).hom
  have w (W : Over V) : (T.obj W).hom ≫ g = h W := by
    change (p.map W.hom).left ≫ ((p.obj V).hom ≫ 𝟙 _) = (p.obj W.left).hom
    rw [Category.comp_id, Over.w]
  obtain ⟨e, he⟩ := chartFlatSliceFunctional g N T (M.over V).val h w
    (fun W => r W.left) (fun W => a W.left) (fun f c => hr f.left c)
    (fun {X Y} f hf x => by
      have eq : (Over.homMk (T.map f).left hf : Over.mk (h X) ⟶ Over.mk (h Y)) =
          p.map f.left := Over.OverMorphism.ext rfl
      rw [eq]
      exact ha f.left x)
    (fun X c x => sa X.left c x)
  let lift : ((M.over V).val ⟶ (O.over V).val) ≃ (M.over V ⟶ O.over V) :=
    ((SheafOfModules.fullyFaithfulForget.{1} ((ringCatSheaf R).over V)).homEquiv
      (X := M.over V) (Y := O.over V)).symm
  refine ⟨e.trans lift, ?_⟩
  intro ℓ W f s
  exact he ℓ (Over.mk f) s

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen flat realization sends a functional to the map whose components
are given by pulling back the functional and evaluating on the chosen sections. -/
@[blueprint "HodgeAtoms.Stack.chartRealizationFunctional"]
theorem chartRealizationFunctional {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (N : QuasicoherentSheaf (AsSmall.down.obj q).base.left) (V : Over q) :
    let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let p := Over.post (X := q) down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (down.obj q).base
    let test := normalSheafChartTests F q rfl
    let g := (test.obj V).hom
    let real := flatSlice_vectorModuleRealization F site q
    let M := real.choose_spec.choose.obj N
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    let O := 𝟙_ (SheafOfModules.{1} (ringCatSheaf R))
    ∃ e : ((Scheme.Modules.pullback g).obj N.obj ⟶ 𝟙_ (test.obj V).left.Modules) ≃
        (M.over V ⟶ O.over V),
    ∀ ℓ (W : Over q) (f : W ⟶ V) (s : M.val.obj (op W)),
      let h : (p.obj W).left ⟶ (test.obj V).left := (p.map f).left
      let hw : h ≫ g = (p.obj W).hom := by
        change (p.map f).left ≫ ((p.obj V).hom ≫ 𝟙 _) = _
        rw [Category.comp_id, Over.w]
      let m := (((real.choose_spec.choose_spec.2.choose.hom.app N).app (op W)) s).down
      (real.choose.hom.app (op W) ((e ℓ).val.app (op (Over.mk f)) s)).down =
        ((Scheme.Modules.pullbackCongr hw.symm).hom.app N.obj ≫
          (Scheme.Modules.pullbackComp h g).inv.app N.obj ≫
          (Scheme.Modules.pullback h).map ℓ ≫ (Scheme.Modules.pullbackObjUnitIso h).hom).val.app (op ⊤) m := by
  intro down p test g real M R O
  have hp : p.IsEquivalence := (skelP_facts F site q).1
  let rings := real.choose
  let modules := real.choose_spec.choose_spec.2.choose
  let r (W : Over q) : (ringCatSheaf R).obj.obj (op W) ≃+* Γ((p.obj W).left, ⊤) :=
    (rings.app (op W)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
  let a (W : Over q) : M.val.obj (op W) ≃+
      Γ((Scheme.Modules.pullback (p.obj W).hom).obj N.obj, ⊤) :=
    (((modules.app N).app (op W)).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift.{0,1}
  obtain ⟨e, he⟩ := chartFunctionalOnOver p R M N.obj V r a
    (fun f c => congrArg ULift.down.{1,0} (ConcreteCategory.congr_hom
        (rings.hom.naturality f.op) c))
    (fun f x => congrArg ULift.down.{1,0} (ConcreteCategory.congr_hom
        ((modules.hom.app N).naturality f.op) x))
    (fun X c x => congrArg ULift.down.{1,0} (real.choose_spec.choose_spec.2.choose_spec N (op X) c x))
  refine ⟨e, ?_⟩
  intro ℓ W f s
  dsimp only
  erw [← he ℓ W f s]
  rfl

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On every flat chart test, the points of a relative symmetric spectrum
are precisely the sections of the internal dual, by evaluation. -/
@[blueprint "HodgeAtoms.Stack.chartFlatDualPointEquiv"]
theorem chartFlatDualPointEquiv {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (N : QuasicoherentSheaf U) (V : Over q) :
    let R := site.structureSheafAsSmall.{0,1,1}.over q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    ∃ e : ((normalSheafChartTests F q hq).obj V ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) ≃
          (SheafOfModules.dual (toFlat.obj N)).val.obj (op V),
      ∀ x, isChartFlatDualPoint F site q hq N V x (e x) := by
  subst U
  intro R toFlat
  let M := toFlat.obj N
  let O := 𝟙_ (SheafOfModules.{1} (ringCatSheaf R))
  obtain ⟨e, he⟩ := chartRealizationFunctional F site q N V
  let points := relativeSpecSymmetricAlgebraPullbackHomEquiv N
    ((normalSheafChartTests F q rfl).obj V)
  refine ⟨points.trans (e.trans (M.ihomObjEquiv O V).symm), ?_⟩
  intro x
  apply (isChartFlatDualPoint_iff_ihom F site q N V x (e (points x))).2
  intro _ _ _ _ _ W f s
  dsimp only
  erw [he (points x) W f s]

end HodgeAtoms.Stack



