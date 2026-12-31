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
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.descent_chart
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.degree_rigid
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_cover
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_cover
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] stackActionQuotientSlicePresentation
  Pseudofunctor.CoGrothendieck.map sliceExtensionTotalComparison
  TauCeti.Stack.twoFiberProduct.fst sliceExtension
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


/-- Isomorphism of a natural family with a second family of stable maps
can be tested on the principal cover. -/
theorem mixedPrincipalDescent
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (Z : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z)
    (_hZ : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
        (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
        a.pair.torsorObject.π Z cover) :
    let M := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T M.stack M.action
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    let z : (a.principalCover q).X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
      (a.principalProjection q).left
    ∀ (Φ Ψ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
      IsNaturalMixedStableMap Y T hT (𝟙 T) n β a Z cover Φ →
      Nonempty (z ≫ Φ ≅ z ≫ Ψ) → Nonempty (Φ ≅ Ψ) := by
  intro M q bm z Φ Ψ hΦ e
  let := degreeStableMapProperty_isClosed Y n β
  let := stableMapObjectProperty_isClosed Z.hom n
  let X := a.pair.torsorObject
  have : GeometricallyConnected X.π.left := torusPair_principal_geometricallyConnected a
  have : Flat X.π.left := X.isTorsor.isFlat
  have : LocallyOfFinitePresentation X.π.left := X.isTorsor.locallyOfFinitePresentation
  have : Surjective X.π.left := X.isTorsor.isSurjective
  have hG : ∀ V : Scheme.{0}, IsGroupoid
      ((sliceExtension (stableMapObjectProperty Z.hom n).fullsubcategory).obj ⟨op V⟩) :=
    (stableMapSliceExtension_groupoid_prestack Z n).1
  have hS : (sliceExtension (stableMapObjectProperty Z.hom n).fullsubcategory).IsPrestack
      Scheme.fppfTopology := (stableMapSliceExtension_groupoid_prestack Z n).2
  have sq := ((isAlgebraicAssociatedBundle_iff _ _ _ _ cover).mp _hZ).1
  have hsq := (Stacks.CategoryTheory.Over.isPullback_iff_left _ _ _ _ sq.w).mp sq
  have data := IsNaturalMixedStableMap.exists_chart Y T hT (𝟙 T) n β a Z cover Φ hΦ
  refine data.elim fun ρ hρ => hρ.2.elim fun p hp => hp.elim fun s hs => ?_
  refine hs.2.elim fun hx hx' => hx'.elim fun hy hy' => hy'.elim fun k hk => ?_
  have compare := mixedPrincipalDescent_of_chart (M := (a.mixed q).X)
    Y.over n (degreeStableMapProperty Y n β) X.E Z (stableMapObjectProperty Z.hom n)
    cover.left X.π.left hsq bm Φ Ψ (fun p => degreeStableMap_section_rigid Y n β p)
  exact compare p (fun x => x.fiber.snd.down.as) hx hy k hk.1 (fun x => (hk.2 x).2.2) e

end HodgeAtoms
