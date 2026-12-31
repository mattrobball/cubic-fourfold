module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.fixed.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fixed_descent
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.sliceExtension_isPrestack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_prestack

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The natural mixed map is fully faithful on every test
by descent along the torsor of the good pair. -/
theorem naturalMixedStableMap_fullFaithful
    (X : SmoothProjectiveComplexVariety) (G : Grp (Over S)) [ModObj G.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hT : IsSplitTorusOver G) {m : ℕ} (σ : GT(m) ⟶ G) (hr : m = 1 ∨ m = 2)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hsq : IsPullback cover.left
      (SemiCartesianMonoidalCategory.fst a.pair.torsorObject.E X.over).left Y.hom
      a.pair.torsorObject.π.left) :
    let M := stableMapEquivariantChowStack X G hT n β σ
    let q := stackActionQuotientForget GT(m) M.stack M.action
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
      (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) →
      IsNaturalMixedStableMap X G hT σ n β a Y cover Φ →
      ∀ V : Scheme.{0}, (Φ.app ⟨op V⟩).toFunctor.Full ∧
        (Φ.app ⟨op V⟩).toFunctor.Faithful := by
  intro M q hM Φ e hΦ V
  let F := stableMapSlicePseudofunctor Y.hom n
  have hp := sliceExtension_isPrestack F Scheme.fppfTopology
    (HilbertGraph.stableMapSliceIsPrestack Y.hom n)
  have hG : ∀ U : Scheme.{0}, IsGroupoid ((sliceExtension F).obj ⟨op U⟩) := by
    intro U
    apply sliceExtension_isGroupoid
    intro W
    constructor
    intro x y f
    exact (ObjectProperty.isoMk ((stableMapObjectProperty Y.hom n).prop ⟨W⟩)
      (X := x) (Y := y) (Core.isoMk f.hom.iso)).isIso_hom
  have h := mixedHomBijectiveOfFixed a q hG (sliceToBase F) Φ e
    (naturalMixedStableMap_fixed X G n β hT σ hr a Y cover hsq hM Φ hΦ) V
  exact ⟨⟨fun {x y} => (h x y).2⟩,⟨fun {x y} => (h x y).1⟩⟩

end HodgeAtoms
