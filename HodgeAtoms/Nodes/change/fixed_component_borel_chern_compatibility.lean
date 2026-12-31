module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fixed_end_borel_descendant_component
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped TensorProduct MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "AS" => Over (AlgSpace.ofScheme.obj S)
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "An(" X ")" => complexAlgebraicSpaceRealization.obj X
local notation "LocH(" X ")" => A ⊗[ℚ] OrdinaryCohomologyRing (An(X)) ℚ
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

variable {r : ℕ} {X : AffineEquivariantDMStack ℂ r} {L : StackOver S}
variable {forget : StackOver.Hom L X.toStackOver} {F : AS}
variable {attaching : StackOver.Hom L (StackOver.ofAlgSpace F)}
variable {c : ConnectedComponents (StackPoints L.X)}

/-- Compatibility of a Borel Chern class with the pullback of a line on the
ambient action quotient. Test against arbitrary localized algebraic cycles
and Borel insertions on the fixed component. -/
@[blueprint "fixed_component_borel_chern_compatibility"]
def FixedComponentBorelChernCompatibility
    (D : FixedEndBorelDescendantComponent X forget attaching c)
    (b : ℕ) [T2Space (An(F))] [ChartedSpace (Fin b → ℝ) (An(F))] [CompactSpace (An(F))]
    (o : TauCeti.HomologicalOrientation (An(F)) (Fin b → ℝ) b)
    (line : StackFiniteLocallyFreeModule (stackActionQuotient (GTor(r)) X.stack X.action).X)
    (ψ : LocH(D.coarse)) : Prop := by
  let I := D.inclusion
  let G := trivialEquivariantDMStack I.stack I.isDM r
  let q := stackActionQuotientMap (GTor(r)) I.stack X.stack
    (trivialCoherentAction (yonedaGrp.obj (GTor(r))) I.stack.val) X.action I.equivariant
  let lineG := stackFiniteLocallyFree_pullback q.left line
  let chern := localizedEquivariantChernCap G lineG 1
  let ev := complexAlgebraicSpaceRealization.map
    (coarseModuliFactorOver I.isDM D.coarseMap D.isCoarse (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component attaching)).val
  let cl := localizedTrivialActionBettiCycleClass r I.stack I.isDM D.proper
    D.coarseMap D.isCoarse D.coefficients
  classical
  let push (x : LocalizedEquivariantChow G) (a : LocH(D.coarse)) :=
    ∑ v ∈ (cl x).support, localizedVirtualBorelPushforward b v o ev A (cl x v) a
  exact ∀ (x : LocalizedEquivariantChow G) (a : LocH(D.coarse)),
    push (chern x) a = push x (ψ * a)

end HodgeAtoms
