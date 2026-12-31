module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.square_cell_compat
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartPair {F X S : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom F S}
    {e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    {W : RelativeConeEmbeddingChart p} {V : RelativeConeEmbeddingChart q}
    (sq : EmbeddingChartMorphism (g := i) (i := 𝟙 S.toSchPseudofunctor) e W V)
    (hc : IsTwoCartesianWithCell i W.toSource V.toSource (schemeStackMap sq.h) sq.c₁) :
    let U := normalSheafChartEtaleObject V
    let T := normalSheafChartEtaleObject W
    let a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object) :=
      ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
    IsDmCartesianChart (i := i) (hF := hF) (hX := hX) ⟨U,T,a⟩ ∧
      relativeChartMap i hF hX U T a = sq.pointMap.base ∧
      let φ : StackInGroupoids.Hom (ofAlgSpace U.object.V) (ofAlgSpace T.object.V) := ofPresheafHom a.1.hom
      ∃ β : (CoGrothendieck.map φ).obj
          (schemePointObject (X := ofAlgSpace U.object.V) (T := U.U) (ofPresheafHom U.chart.inv.hom)) ⟶
          schemePointObject (X := ofAlgSpace T.object.V) (T := T.U) (ofPresheafHom T.chart.inv.hom),
        β.base = relativeChartMap i hF hX U T a ∧
        sq.pointMap = squareCellComponent U.object.v i φ T.object.v
          a.2.symm (schemePointObject (X := ofAlgSpace U.object.V) (T := U.U) (ofPresheafHom U.chart.inv.hom)) ≫
          (CoGrothendieck.map T.object.v).map β := by
  intro U T
  let y := schemePointObject (X := ofAlgSpace U.object.V) (T := U.U) (ofPresheafHom U.chart.inv.hom)
  let z := schemePointObject (X := ofAlgSpace T.object.V) (T := T.U) (ofPresheafHom T.chart.inv.hom)
  let φ := AlgSpace.ofScheme.map sq.h
  have hx : ∀ j : StackInGroupoids.Hom (schemeStack V.U) (schemeStack W.U),
      ∀ h : schemeStackMap sq.h = j,
      ∃ (c : (V.toSource ≫ i : (schemeStack V.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ j ≫ W.toSource)
        (_ : c.symm = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h.symm) W.toSource ≪≫ sq.c₁.symm)
        (_ : IsTwoCartesianWithCell i W.toSource V.toSource j c)
        (β : (CoGrothendieck.map j).obj y ⟶ z),
        sq.pointMap = squareCellComponent V.toSource i j W.toSource c y ≫
          (CoGrothendieck.map W.toSource).map β := by
    rintro _ rfl
    obtain ⟨β,hβ⟩ := sq.pointMap_as_pair
    refine ⟨sq.c₁,by apply Iso.ext; simp [Bicategory.whiskerRightIso],hc,β,?_⟩
    have hh := squareCellComponent_eq_ι_map V.toSource i (schemeStackMap sq.h) W.toSource sq.c₁
      V.U (ULift.up (Discrete.mk (𝟙 V.U)))
    exact hβ.trans (congrArg (fun m => m ≫ (CoGrothendieck.map W.toSource).map β) hh.symm)
  obtain ⟨c,hc₁,cart,β,hβ⟩ := hx (ofPresheafHom φ.hom) (schemeStackMap_def sq.h)
  let a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object) := ⟨φ,c.symm⟩
  have he : relativeChartMap i hF hX U T a = sq.pointMap.base := by
    rw [sq.pointMap_base]
    apply yoneda.map_injective
    rw [relativeChartMap_yonedaMap]
    change 𝟙 _ ≫ yoneda.map sq.h ≫ 𝟙 _ = _
    simp
  rw [← hc₁]
  refine ⟨cart,he,β,?_,hβ⟩
  have hb := congrArg Pseudofunctor.CoGrothendieck.Hom.base hβ
  rw [he]
  exact (Category.id_comp β.base).symm.trans
    ((congrArg (fun k => k ≫ β.base) (squareCellComponent_base V.toSource i
      (show StackInGroupoids.Hom (schemeStack V.U) (schemeStack W.U) from ofPresheafHom φ.hom)
      W.toSource c y).symm).trans hb.symm)

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartArrow {F X S : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X S} {q : StackInGroupoids.Hom F S}
    {e : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    {W : RelativeConeEmbeddingChart p} {V : RelativeConeEmbeddingChart q}
    (sq : EmbeddingChartMorphism (g := i) (i := 𝟙 S.toSchPseudofunctor) e W V)
    (hc : IsTwoCartesianWithCell i W.toSource V.toSource (schemeStackMap sq.h) sq.c₁) :
    let U := normalSheafChartEtaleObject V
    let T := normalSheafChartEtaleObject W
    ∃ a : ((sectionPairFunctor i hX hF).obj T.object).obj.obj (op U.object),
      IsDmCartesianChart (i := i) (hF := hF) (hX := hX) ⟨U,T,a⟩ ∧
      relativeChartMap i hF hX U T a = sq.pointMap.base ∧
      let φ : StackInGroupoids.Hom (ofAlgSpace U.object.V) (ofAlgSpace T.object.V) := ofPresheafHom a.1.hom
      ∃ β : (CoGrothendieck.map φ).obj
          (schemePointObject (X := ofAlgSpace U.object.V) (T := U.U) (ofPresheafHom U.chart.inv.hom)) ⟶
          schemePointObject (X := ofAlgSpace T.object.V) (T := T.U) (ofPresheafHom T.chart.inv.hom),
        β.base = relativeChartMap i hF hX U T a ∧
        sq.pointMap = squareCellComponent U.object.v i φ T.object.v
          a.2.symm (schemePointObject (X := ofAlgSpace U.object.V) (T := U.U) (ofPresheafHom U.chart.inv.hom)) ≫
          (CoGrothendieck.map T.object.v).map β := by
  intro U T
  exact ⟨⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
    (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩,
    coneSpecialization_chartPair hF hX sq hc⟩

end HodgeAtoms
