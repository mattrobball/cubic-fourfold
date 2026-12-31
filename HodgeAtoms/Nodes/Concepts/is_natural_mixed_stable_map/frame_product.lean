module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.parameter_presentation
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.quotient_spans
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.connected_descent
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Pointwise isomorphisms into a separated DM stack suffice on a product
with a quotient by a smooth geometrically connected group. -/
theorem iso_of_pointwise_on_quotient_product {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {S : Scheme.{u}} {P : StackInGroupoids.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (H W : Over S) [GrpObj H] [ModObj H W] [Smooth H.hom] [GeometricallyConnected H.hom]
    (θ : F ⟶ quotientSlice H W) (hθ : ∀ V : Over S, (θ.app ⟨op V⟩).toFunctor.IsEquivalence)
    (U : Over S) (p : StackInGroupoids.Hom P (StackOver.ofSlice F hG hS).X)
    (b : StackInGroupoids.Hom P (schemeStack U.left))
    (e : (p ≫ (StackOver.ofSlice F hG hS).toBase :
        P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ b ≫ schemeStackMap U.hom)
    (sq : IsTwoCartesianWithCell (StackOver.ofSlice F hG hS).toBase (schemeStackMap U.hom) p b e)
    (f g : P.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (point : ∀ x, ∃ i : (map f).obj x ≅ (map g).obj x, i.hom.base = 𝟙 x.base) :
    Nonempty (f ≅ g) := by
  let M := StackOver.ofSlice F hG hS
  let Q := quotientSlice H W
  let J : M.X.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck :=
    sliceExtensionTotalComparison F ⋙ map θ
  have := sliceExtensionTotalComparison_isEquivalence F
  have := coGrothendieckMap_isEquivalence θ (fun V => hθ V.as.unop)
  have : J.IsEquivalence := inferInstanceAs
    (sliceExtensionTotalComparison F ⋙ map θ).IsEquivalence
  let α : J ⋙ forget Q ⋙ Over.forget S ≅ forget M.X.toSchPseudofunctor :=
    sliceExtensionTotalComparisonProjection F
  have hα (x : M.X.toSchPseudofunctor.CoGrothendieck) :
      α.hom.app x ≫ M.str x.fiber = (J.obj x).base.hom := by
    rcases x with ⟨V, ⟨y, hy⟩⟩
    change y.base.left = V at hy
    subst V
    exact Category.id_comp y.base.hom
  obtain ⟨p₀, r, hp, _, lift⟩ := quotientSlice_frame_spans H W
  obtain ⟨a, d, q, t, hq, hl⟩ := stack_product_spans U p b e sq J α hα _ _ p₀ r lift
  have cov (x : P.toSchPseudofunctor.CoGrothendieck) :
      GeometricallyConnected ((map f).map (q x)).base ∧ Flat ((map f).map (q x)).base ∧
        LocallyOfFinitePresentation ((map f).map (q x)).base := by
    let y := J.obj ((map p).obj x)
    let X : QuotientStackObj H W y.base := y.fiber
    let := X.act
    have : IsFppfGTorsor (G := H) X.π := X.isTorsor
    have hi : Nonempty (Arrow.mk (p₀ y).base.left ≅ Arrow.mk (q x).base) := hq x
    rw [hp y] at hi
    obtain ⟨i⟩ := hi
    exact ⟨(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) i).mp
      (IsFppfGTorsor.geometricallyConnected (G := H) X.π),
      (MorphismProperty.arrow_mk_iso_iff (@Flat) i).mp X.isTorsor.isFlat,
      (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) i).mp
        X.isTorsor.locallyOfFinitePresentation⟩
  have hs (x : P.toSchPseudofunctor.CoGrothendieck) :
      Z.str ((map f).obj x).fiber = Z.str
        ((Z.X.toSchPseudofunctor.map (𝟙 x.base).op.toLoc).toFunctor.obj ((map g).obj x).fiber) := by
    obtain ⟨i, hi⟩ := point x
    rw [← hi]
    exact hom_eq (yoneda.obj _) (T := x.base) ((Z.toBase.app ⟨op x.base⟩).toFunctor.map i.hom.fiber)
  obtain ⟨i, hi⟩ := point a
  obtain ⟨l, h⟩ := exists_natIso_of_connected_spans hDM hSep (map f) (map g)
    (Iso.refl (forget P.toSchPseudofunctor)) hs a d q t hl cov i hi
  exact strongTransIso_of_mapIso f g l h

end HodgeAtoms.Stack
