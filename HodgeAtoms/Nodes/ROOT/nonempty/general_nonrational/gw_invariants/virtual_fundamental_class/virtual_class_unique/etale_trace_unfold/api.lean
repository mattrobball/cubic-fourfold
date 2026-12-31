module

public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.etaleNodalTraceDuality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Ring[X])))

/-- Unfolding of the étale nodal trace duality as the abstract trace-duality morphism for the
internal evaluation pairing `traceEvalPair`. -/
theorem etaleNodalTraceDuality_eq_traceDualityMorphism
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (A H : DerivedCategory.{u + 1} (Mod[X]))
    (trace : (R(E[f,hS,hX])).obj H ⟶ Unit[S]) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[S])
    letI : (ringedToposTotalLeftPullback (Ring[S]) (Ring[X]) E[f,hS,hX]).Braided :=
      pullback_symmetric_monoidal _ _ E[f,hS,hX]
    etaleNodalTraceDuality f hX hS A H trace =
      HodgeAtoms.traceDualityMorphism
        (derivedPullbackDirectImageAdjunction (Ring[S]) (Ring[X]) E[f,hS,hX]).derivedAdj
        (HodgeAtoms.Stack.traceEvalPair A H) trace := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := derivedSheafMonoidalClosedData (Ring[S])
  let E := E[f,hS,hX]
  letI : (ringedToposTotalLeftPullback (Ring[S]) (Ring[X]) E).Braided :=
    pullback_symmetric_monoidal _ _ E
  unfold etaleNodalTraceDuality HodgeAtoms.Stack.traceEvalPair
  rfl

end HodgeAtoms.Stack
