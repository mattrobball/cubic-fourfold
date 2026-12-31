module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_derived_adjunction.api
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPushforward.AdjunctionCommShift

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
attribute [local instance] _root_.Child1
local notation "cochain" => ComplexShape.up ℤ

/-- The shift on left pullback induced from direct image is compatible with
the canonical comparison on cochains. -/
theorem bigJFixed_adj_shift :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    letI := unboundedTotalDirectImageCommShift φ
    letI := (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.leftAdjointCommShift ℤ
    NatTrans.CommShift (ringedToposPullbackCochainComparison R S φ) ℤ := by
  let : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let := unboundedTotalDirectImageCommShift φ
  let W := HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S)) cochain
  let h := hasRightDerived_of_kInjectiveReplacement φ
    (fun Y => unbounded_k_injective_replacement _ _ (ringCatSheaf S) Y)
  let G := (moduleDirectImage φ).mapHomologicalComplex cochain ⋙ DerivedCategory.Q
  let : G.HasRightDerivedFunctor W := h.choose_spec
  let β : G ⟶ DerivedCategory.Q ⋙ unboundedTotalDirectImage φ := G.totalRightDerivedUnit DerivedCategory.Q W
  let O := modulePullbackDirectImageAdjunction R S φ
  let A := O.mapHomologicalComplex cochain
  have : A.CommShift ℤ := by
    refine Adjunction.CommShift.mk' (adj := A) (A := ℤ) ?_
    infer_instance
  have : NatTrans.CommShift β ℤ :=
    Functor.IsRightDerivedFunctor.natTrans_commShift (G.totalRightDerived DerivedCategory.Q W) (G.totalRightDerivedUnit DerivedCategory.Q W) W ℤ
  rw [derivedPullbackDirectImageAdjunction_derivedAdj]
  exact Stacks.CategoryTheory.Adjunction.natTrans_commShift_of_unit_fac A
    (ringedToposDerivedAdjunction R S φ O) (ringedToposPullbackCochainComparison R S φ) β
    (ringedToposDerivedAdjunction_squares R S φ O).1 ℤ

end HodgeAtoms.Stack
