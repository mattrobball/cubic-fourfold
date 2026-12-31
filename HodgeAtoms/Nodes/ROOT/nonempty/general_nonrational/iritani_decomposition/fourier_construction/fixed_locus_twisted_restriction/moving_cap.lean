module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_cap
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- A nonnilpotent line cap on an actual connected fixed component has a
nonzero character, with nilpotent cap after removing this character. -/
theorem bigJFixed_moving_cap
    (X : AffineEquivariantDMStack ℂ 1) {L : StackOver S}
    (forget : StackOver.Hom L X.toStackOver) (c : ConnectedComponents (StackPoints L.X))
    (I : FixedComponentLocalizationInclusion X forget c) :
    let F := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ M : StackFiniteLocallyFreeModule (stackActionQuotient T F.stack F.action).X,
    (∀ x, ∀ t : x.base, (M.pullback x).rank t = 1) →
    ¬ IsNilpotent (localizedEquivariantChernCap F M 1) →
    ∃ (V : StackFiniteLocallyFreeModule (stackActionQuotient T F.stack F.action).X)
      (χ : ULift.{0} (Fin 1) →₀ ℤ), χ ≠ 0 ∧
      (∀ x, ∀ t : x.base, (V.pullback x).rank t = 1) ∧
      IsNilpotent (localizedEquivariantChernCap F V 1) ∧
      localizedEquivariantChernCap F M 1 = localizedEquivariantChernCap F
        (stackFiniteLocallyFree_tensor V (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T F.stack F.action).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ))) 1 := by
  have : ConnectedSpace (StackPoints (StackOver.ofSlice I.stack.val I.stack.property.1 I.stack.property.2).X) :=
    fixedComponent_connectedSpace I.component.left c I.isComponent
  obtain ⟨d, hd⟩ := torsorQuotientCoconeDescent (𝟙 T) I.stack I.stack
    (trivialCoherentAction (yonedaGrp.obj T) I.stack.val) (𝟙 _)
  exact fun M hM hm => (bigJFixed_component_cap I.stack I.isDM hd M hM).resolve_left hm


end HodgeAtoms
