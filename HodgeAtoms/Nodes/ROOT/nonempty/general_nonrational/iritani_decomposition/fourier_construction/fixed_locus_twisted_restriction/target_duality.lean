module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)


/-- The trace identifies the arrow on dualizing twists with the dual of
the arrow on tangent sections. Both vertical maps are specified by the
canonical biduality and trace maps. -/
theorem bigJFixed_target_duality
    {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hp : IsProperNodalFamily π)
    (tr : SchemeNodalTraceFamily.{0}) (hnorm : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (hc : hasAffineNodalSchemeCharts π)
    {A B : D[U]} (hA : IsBundleComplex A) (hB : IsBundleComplex B) (α : A ⟶ B) :
    letI := derivedSheafMonoidalClosedData Ret[M]
    letI := derivedSheafMonoidalClosedData Ret[U]
    let η := inducedEtaleRingedToposMorphism π hM hU
    letI : (ringedToposTotalLeftPullback Ret[M] Ret[U] η).Braided :=
      pullback_symmetric_monoidal _ _ η
    let R := unboundedTotalDirectImage η
    let D₀ := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D₀.line
    let t := D₀.trace ≫ (etaleDerivedTensorUnitIso M).inv
    let v := fun V : D[U] => R.map (TauCeti.doubleDualMap V ▷ H) ≫
      traceDualityMorphism (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj
        (traceEvalPair (complexDual V) H) t
    IsIso (v A) ∧ IsIso (v B) ∧
      R.map (α ▷ H) ≫ v B = v A ≫ complexDualMap (R.map (complexDualMap α)) := by
  intro η R D₀ H t v
  let _ := derivedSheafMonoidalClosedData Ret[M]
  let _ := derivedSheafMonoidalClosedData Ret[U]
  let _ : (ringedToposTotalLeftPullback Ret[M] Ret[U] η).Braided :=
    pullback_symmetric_monoidal _ _ η
  have hi (V : D[U]) (hv : IsBundleComplex V) : IsIso (v V) := by
    obtain ⟨W,hw,⟨e⟩⟩ := complexDual_isBundleComplex hv
    obtain ⟨cu,cm,du,dm,pr,fl,fp,ch⟩ := hp
    have hd : IsIso (TauCeti.doubleDualMap V) := bigJFixed_bundle_bidual hv
    have ht : IsIso (traceDualityMorphism (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj
        (traceEvalPair (complexDual V) H) t) :=
      exists_dual_traceDuality_isIso π hU hM cu cm du dm pr fl fp ch tr hnorm system hc hw e
    dsimp only [v]
    infer_instance
  exact ⟨hi A hA, hi B hB, bigJFixed_target_trace
    (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj t α⟩

end HodgeAtoms.Stack
