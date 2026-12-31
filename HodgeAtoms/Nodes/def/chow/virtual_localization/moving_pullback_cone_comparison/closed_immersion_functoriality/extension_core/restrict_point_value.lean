module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_point
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_presents_restriction
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
open Pseudofunctor.CoGrothendieck
set_option cleanup.letToHave false in
/-- Restricting a compatible section along an embedding chart over the identity
restricts its value along the point map of that chart. -/
theorem coneSpecialization_restrictPointValue {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (B : StackFiniteLocallyFreeModule X) (W W' : RelativeConeEmbeddingChart p)
    (sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      ((λ_ p) ≪≫ (ρ_ p).symm) W W') :
    let Z := (normalSheafChartEtaleObject W).object
    let Z' := (normalSheafChartEtaleObject W').object
    let t : Z' ⟶ Z := ⟨AlgSpace.ofScheme.map sq.h, (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := (schemeStack W'.U).toSchPseudofunctor) (b := X.toSchPseudofunctor) W'.toSource).symm ≪≫ sq.c₁ ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def sq.h)) W.toSource⟩
    ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z),
      ((stackFiniteLocallyFree_etalePresheaf B.carrier).map t.op s).1
        (Functor.elementsMk Z'.V.obj (op W'.U) (𝟙 W'.U)) =
      B.carrier.val.map sq.pointMap.op (s.1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U))) := by
  intro Z Z' t s
  obtain ⟨r,_,hr⟩ := chartRestriction_point (F := X) (normalSheafChartEtaleObject W')
    (normalSheafChartEtaleObject W) t
  have eq := hr B s
  let d := sq.c₁ ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def sq.h)) W.toSource
  obtain ⟨b,hb⟩ := coneSpecialization_pointFactor (X := X) (W := W'.U) W.toSource
    d (schemeStackMap_def sq.h).symm sq.c₁ (by
      dsimp only [d]
      let u := whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def sq.h)) W.toSource
      change sq.c₁ = (sq.c₁ ≪≫ u) ≪≫ u.symm
      simp) sq.pointMap sq.pointMap_as_pair
  rw [(nonempty_isTerminal_schemeStack_id W.U).some.hom_ext b r] at hb
  erw [hb]
  have ht : (t.α (op W'.U) (𝟙 W'.U)).hom = (d.hom.as.app ⟨op W'.U⟩).toNatTrans.app ⟨⟨𝟙 W'.U⟩⟩ := by
    unfold EtaleSiteHom.α
    erw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change 𝟙 _ ≫ _ = _
    erw [Category.id_comp]
    rfl
  erw [ht] at eq
  exact eq
end HodgeAtoms.Stack
