module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_single_flf_isIso

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false

local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" =>
  nativeZariskiDerivedLift T ⋙ CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _
    (etaleZariskiRingedToposMorphism T)

/-- Base change of a prestable family along a scheme map admits a Cartesian
stack square with invertible comparison at any object presented by a
single finite locally free module on the source scheme. -/
theorem exists_prestableSquare_isIso_of_single
    {C T V : Scheme.{0}} [CompactSpace T] [QuasiSeparatedSpace T]
    [CompactSpace V] [QuasiSeparatedSpace V]
    (p : C ⟶ T) [PrestableFamily p] (v : V ⟶ T)
    (A : DerivedCategory.{1} (DifferentialStackModules (schemeStack C)))
    (hA : ∃ (n : ℤ) (W : C.Modules), Scheme.Modules.isFiniteLocallyFree C W ∧
      Nonempty (A ≅ (J[C]).obj ((DerivedCategory.singleFunctor C.Modules n).obj W))) :
    ∃ t : TwoCartesianSquareAt (schemeStackMap p) (schemeStackMap v)
        (schemeStackMap (pullback.fst p v)) (schemeStackMap (pullback.snd p v)),
      IsIso (nodalCartesianDerivedComparison t (DM[C]) (DM[T]) (DM[pullback p v]) (DM[V]) A) := by
  obtain ⟨n, W, hW, ⟨e⟩⟩ := hA
  have pb := IsPullback.of_hasPullback p v
  obtain ⟨Q, ha, hf, hs⟩ := schemePullbackIsTwoCartesian pb
  let t := TwoCartesianSquareAt.mk Q ha hf hs
  have hc : cartesianSquareCell t = schemeNodalSquareCell pb := by
    apply Iso.ext
    ext i x
    exact Discrete.hom_eq
  have h := nodalCartesianDerivedComparison_isIso_of_single_flf pb t hc n W hW
  refine ⟨t, ?_⟩
  rw [nodalCartesianDerivedComparison_eq_mate] at h ⊢
  exact (NatTrans.isIso_app_iff_of_iso _ e).mpr h

end HodgeAtoms.Stack
