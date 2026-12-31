module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_data.api
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_alignment
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_base
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.lift_alignment
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_chart
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_cover_product
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_natural

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


/-- Normalize the two gluing maps separately. When the resulting maps agree
after a base-preserving change of source, the families agree on the principal cover. -/
theorem mixedPrincipalComparison
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (Z : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z) :
    let M := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T M.stack M.action
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    let z : (a.principalCover q).X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
      (a.principalProjection q).left
    let r := (a.toQuotient q).left
    ∀ (Φ₁ Φ₂ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
      Nonempty ((Φ₁ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm) →
      Nonempty ((Φ₂ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm) →
      IsNaturalMixedStableMap Y T hT (𝟙 T) n β a Z cover Φ₁ →
      IsNaturalMixedStableMap Y T hT (𝟙 T) n β a Z cover Φ₂ →
      ∃ L₁ L₂ : StackOver.Hom (a.mixed q) (a.mixed q),
        L₁.left.vcomp bm = bm ∧ L₂.left.vcomp bm = bm ∧
        L₁.left.vcomp r = r ∧ L₂.left.vcomp r = r ∧
        ∀ τ : StackOver.Hom (a.mixed q) (a.mixed q), τ.left.vcomp bm = bm →
          Nonempty ((show (a.mixed q).X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor from
            τ.left.vcomp L₁.left) ≅ L₂.left) →
          Nonempty (z ≫ Φ₂ ≅ z ≫ (Pseudofunctor.StrongTrans.vcomp τ.left Φ₁)) := by
  intro M q bm z r Φ₁ Φ₂ h₁ h₂ n₁ n₂
  let := degreeStableMapProperty_isClosed Y n β
  let := stableMapObjectProperty_isClosed Z.hom n
  have data := IsNaturalMixedStableMap.exists_chart Y T hT (𝟙 T) n β a Z cover
  refine (data Φ₁ n₁).elim fun ρ hρ => (data Φ₂ n₂).elim fun σ hσ => ?_
  have aligned := mixedCanonicalWitnessAlignment a M.stack M.action ρ σ hρ.1 hσ.1
  refine aligned.elim fun L₁ h => h.elim fun L₂ hL => ?_
  refine ⟨L₁, L₂, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, ?_⟩
  intro τ ht he
  have hi := hL.2.2.2.2 τ.left he.some
  let b := schemeStackMap a.pair.torsorObject.π.left
  refine mixedPrincipalBaseIso bm b (sliceToBase (stableMapSlicePseudofunctor Z.hom n))
    Φ₁ Φ₂ h₁ h₂ τ.left ht ?_
  intro e L hb
  refine (principalCover_stableMap_product_square Y n β hT a).elim fun p hp =>
    hp.elim fun j hj => ?_
  have natural := mixedPrincipalNatural Y n β a.pair.torsorObject.E p _ j hj
  let P := stackActionQuotientSlicePresentation T M.stack M.action
  have compare := mixedPrincipalChartComparison (D := (a.principalCover q).X)
    Y.over n (degreeStableMapProperty Y n β) Z (stableMapObjectProperty Z.hom n)
    T M.action (fun V => HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β (op V))
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} bm b)
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left a.classifying.left)
    (sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor)
    ⟨a.pair.quotient, a.pair.torsorObject⟩ (fun x => x.fiber.snd.down.as) cover.left
    (actionQuotientUnderlyingTestMarking T M.stack M.action).val
  have hh := compare natural Φ₁ Φ₂ ρ σ hρ.2 hσ.2
  have lift := mixedPrincipalLiftAlignment bm b τ.left
    (H := (quotientSlice (T).X (Over.mk (𝟙 S))).CoGrothendieck)
    (F := (((torsorTotalSpace T).op ⋙ coherentEquivariantMapsFunctor T M.action).toPseudofunctor.comp
      (𝟭 Cat.{1, 1}).toPseudofunctor'))
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left a.classifying.left)
    (sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor)
    ⟨a.pair.quotient, a.pair.torsorObject⟩ ρ σ hi e
  refine hh L (fun _ => rfl) hb ?_
  intro x
  have hx := lift x
  dsimp only [P, L, bm, b, q, M] at hx ⊢
  with_reducible exact hx

end HodgeAtoms
