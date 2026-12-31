module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))


attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking

/-- The two successive projections from the principal cover to the
action quotient forget only arrows in scheme fibres. -/
theorem principalQuotient_faithful {r : ℕ} {v d : ℤ}
    {Q : StackOver S} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (V : Scheme.{0}ᵒᵖ) :
    (((a.principalProjection q).left.app ⟨V⟩).toFunctor ⋙
      ((a.toQuotient q).left.app ⟨V⟩).toFunctor).Faithful := by
  refine ⟨fun {x y f g} h => ?_⟩
  exact CategoricalPullback.Hom.ext
    (CategoricalPullback.Hom.ext h (Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _)) (Subsingleton.elim (α := Discrete.mk _ ⟶ Discrete.mk _) _ _)

/-- A natural comparison on curves transports fibrewise faithfulness
between two diagrams of marked maps. -/
theorem markedCurveComparison_faithful {D : SchPseudofunctor.{0}}
    {B V B' V' : Scheme.{0}} {s : V ⟶ B} {s' : V' ⟶ B'} {n : ℕ}
    (P : (markedMapSlicePseudofunctor s n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor s' n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (g : D ⟶ sliceExtension P.fullsubcategory)
    (p : D ⟶ sliceExtension Q.fullsubcategory)
    (hp : ∀ T : Scheme.{0}ᵒᵖ, (p.app ⟨T⟩).toFunctor.Faithful) :
    let GY := map g ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let GX := map p ⋙ sliceExtensionTotalComparison Q.fullsubcategory
    ∀ (κ : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural P Q GY GX κ →
      ∀ T : Scheme.{0}ᵒᵖ, (g.app ⟨T⟩).toFunctor.Faithful := by
  intro GY GX κ hn
  have h := (markedMapTotalCurveNatural_iff P Q GY GX κ).mp hn
  have := coGrothendieck_map_faithful p hp
  have := sliceExtensionTotalComparison_isEquivalence Q.fullsubcategory
  refine component_faithful_of_coGrothendieck_map_faithful g ⟨fun {x y f f'} he => ?_⟩
  apply (map p).map_injective
  apply (sliceExtensionTotalComparison Q.fullsubcategory).map_injective
  apply markedMapTotalCurveMap_ext Q
  · have hb : f.base = f'.base := congrArg (fun k => k.base) he
    rw [sliceExtensionTotalComparison_map_base_left_map, sliceExtensionTotalComparison_map_base_left_map, hb]
  · have hy : GY.map f = GY.map f' := congrArg (sliceExtensionTotalComparison P.fullsubcategory).map he
    apply (cancel_epi (κ x).hom).mp
    exact (h x y f).symm.trans ((congrArg (fun k => markedMapTotalCurveMap P k ≫ (κ y).hom) hy).trans
      (h x y f'))

/-- On the principal cover every arrow of a natural mixed family
is detected by its image in the relative stable-map stack. -/
theorem naturalMixedStableMap_principal_faithful
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget GTor(r) M.stack M.action
    ∀ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n),
      IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ →
      ∀ V : Scheme.{0}, (((a.principalProjection q).left.app ⟨op V⟩).toFunctor ⋙
        (Φ.app ⟨op V⟩).toFunctor).Faithful := by
  intro M q Φ hΦ
  let := degreeStableMapProperty_isClosed X n β
  let := stableMapObjectProperty_isClosed Y.hom n
  unfold IsNaturalMixedStableMap IsNaturalMixedStableMap.family at hΦ
  obtain ⟨p, ⟨e⟩, _, _, _, _, _, _, κ, hn, _⟩ := hΦ
  refine fun V => markedCurveComparison_faithful (stableMapObjectProperty Y.hom n)
    (degreeStableMapProperty X n β) ((a.principalProjection q).left ≫ Φ) p ?_ κ hn (op V)
  intro U
  have := principalQuotient_faithful a q U
  exact Functor.Faithful.of_comp_iso (F := (p.app ⟨U⟩).toFunctor)
    (H := ((a.principalProjection q).left.app ⟨U⟩).toFunctor ⋙ ((a.toQuotient q).left.app ⟨U⟩).toFunctor)
    (G := ((stackActionQuotientAtlasMap GTor(r) M.stack M.action).left.app ⟨U⟩).toFunctor)
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.symm ⟨U⟩))

end HodgeAtoms
