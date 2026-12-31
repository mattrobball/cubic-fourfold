module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.cancel_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_family_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.apex_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.factor_nodal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.prestable_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.affine_reduction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat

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

/-- For a family with affine nodal charts, one may test arbitrary base
change on the coefficients over étale scheme charts. It suffices that each
such restriction is a single finite locally free module up to isomorphism. -/
theorem nodalCartesianDerivedComparison_isIso_of_etalePresentations
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (s : TwoCartesianSquareAt f g k q)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hc : hasAffineNodalSchemeCharts f)
    (hq : IsRepresentableWith (fun _ _ _ => True) q)
    (hc' : hasAffineNodalSchemeCharts q)
    (A : DerivedCategory.{1} (DifferentialStackModules X))
    (hA : ∀ U : NodalSchemeChart f, IsRepresentableWith (HoldsViaSome @Etale) U.toBase →
      ∃ (n : ℤ) (W : U.curve.Modules), Scheme.Modules.isFiniteLocallyFree U.curve W ∧
        Nonempty ((dmStackDerivedPullback U.toCurve hX DM[U.curve]).obj A ≅
          (J[U.curve]).obj ((DerivedCategory.singleFunctor U.curve.Modules n).obj W))) :
    IsIso (nodalCartesianDerivedComparison s hX hS hY hT A) := by
  refine nodalCartesianDerivedComparison_isIso_of_affineCharts s hX hS hY hT hq hc' A ?_
  intro U _
  refine schemeStack_etaleDerived_isIso_of_etaleCover U.base _ ?_
  intro x
  obtain ⟨D, V, v, u, _, hD, hV, hv, hit, ⟨e⟩⟩ :=
    exists_etale_factor_nodalChart f hS hc U.toBase x
  refine ⟨V, v, hv, hit, ?_⟩
  let := D.baseCompact
  let := D.baseQuasiSeparated
  let := D.prestable
  let := U.prestable
  have hP := dmStackFibreProduct_isDeligneMumford f ((schemeStackMap v).vcomp U.toBase)
    hX hS DM[V]
  obtain ⟨t, ht⟩ := exists_prestableSquare_isIso_of_single D.family u
    ((dmStackDerivedPullback D.toCurve hX DM[D.curve]).obj A) (hA D hD)
  have hd := nodalCartesianDerivedComparison_isIso_of_etale D.cartesian
    hX hS DM[D.curve] DM[D.base] hf hD A
  obtain ⟨o, ho⟩ := exists_isIso_comparison_of_composite D.cartesian t e.symm
    hX hS DM[D.curve] DM[D.base] DM[pullback D.family u] DM[V] A hd ht
  have hcanon := (nodalCartesianDerivedComparison_isIso_iff o hX hS
    DM[pullback D.family u] DM[V] hP A).mp ho
  obtain ⟨Q, ha, hfst, hsnd⟩ := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback U.family v)
  let t' := TwoCartesianSquareAt.mk Q ha hfst hsnd
  have hu : IsRepresentableWith (fun _ _ _ => True) (schemeStackMap U.family) := by
    have h := schemeStackMap_representableFlat U.family
    exact ⟨h.1, h.2.1, fun W w => ⟨(h.2.2 W w).choose, trivial⟩⟩
  have ht' := nodalCartesianDerivedComparison_isIso_of_etale t'
    DM[U.curve] DM[U.base] DM[pullback U.family v] DM[V] hu
    (schemeStackMap_representableEtale v) ((dmStackDerivedPullback U.toCurve hX DM[U.curve]).obj A)
  obtain ⟨o', he⟩ := exists_cartesianSquareCell_hcomp U.cartesian t'
  have ho' := (nodalCartesianDerivedComparison_isIso_iff o' hX hS
    DM[pullback U.family v] DM[V] hP A).mpr hcanon
  exact isIso_map_of_pastedComparison U.cartesian t' o' he hX hS DM[U.curve] DM[U.base]
    DM[pullback U.family v] DM[V] A ho' ht'

end HodgeAtoms.Stack

