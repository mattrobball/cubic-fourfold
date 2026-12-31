module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Data.Finsupp.Interval

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The stable-map degree component with its actual postcomposition action,
restricted through the specified homomorphism of split tori. -/
@[blueprint "stable_map_equivariant_chow_stack"]
def stableMapEquivariantChowStack (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over B)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) :
    AffineEquivariantDMStack ℂ r := by
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let X : FppfSliceStack B := ⟨(degreeStableMapProperty Y n β).fullsubcategory,
    HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
    HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩
  let A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val :=
    degreeStableMapCoherentAction Y T hT n β
  have hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β) := by
    obtain ⟨_, _, hft, hDM, hsep, _⟩ := stableMapDMRealization_properties.{0} Y n β
    exact ⟨hDM, hsep, hft⟩
  exact { stack := X, action := A.restrictGroup (yonedaGrp.map ρ), isDM := hM }

end HodgeAtoms.Stack
