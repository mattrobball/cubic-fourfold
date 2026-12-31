module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.cancel_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_family_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false

local notation "DM[" S "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)

/-- It suffices to check a derived base-change comparison on the nodal
scheme charts with affine base when the new family is representable and
admits affine nodal scheme charts. -/
theorem nodalCartesianDerivedComparison_isIso_of_affineCharts
    {X S Y T : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (s : TwoCartesianSquareAt f g k q)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hq : IsRepresentableWith (fun _ _ _ => True) q)
    (hc : hasAffineNodalSchemeCharts q)
    (A : DerivedCategory.{1} (DifferentialStackModules X))
    (ha : ∀ U : NodalSchemeChart f, IsAffine U.base →
      IsIso (nodalCartesianDerivedComparison U.cartesian hX hS DM[U.curve] DM[U.base] A)) :
    IsIso (nodalCartesianDerivedComparison s hX hS hY hT A) := by
  obtain ⟨B, b, hb, hb'⟩ := hT.exists_etale_atlas
  refine dmStack_etaleDerived_isIso_of_atlasRefinement hT b hb hb' _ ?_
  intro x
  obtain ⟨U, r, haff, hr, hhit, ⟨α⟩⟩ := (hasAffineNodalSchemeCharts_iff q).mp hc B b x
  refine ⟨U.base, r, U.toBase, hr, hhit, ⟨α⟩, ?_⟩
  have hEt : IsRepresentableWith (HoldsViaSome @Etale) U.toBase :=
    isRepresentableWith_of_iso α
      (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale r) hb)
  obtain ⟨outer, he⟩ := exists_cartesianSquareCell_hcomp s U.cartesian
  let V : NodalSchemeChart f :=
    ⟨U.base, U.baseCompact, U.baseQuasiSeparated, U.curve, U.toBase.vcomp g,
      U.toCurve.vcomp k, U.family, U.prestable, outer⟩
  have ho : IsIso (nodalCartesianDerivedComparison outer hX hS DM[U.curve] DM[U.base] A) :=
    ha V haff
  have hi := nodalCartesianDerivedComparison_isIso_of_etale U.cartesian
    hY hT DM[U.curve] DM[U.base] hq hEt ((dmStackDerivedPullback k hX hY).obj A)
  exact isIso_map_of_pastedComparison s U.cartesian outer he hX hS hY hT
    DM[U.curve] DM[U.base] A ho hi

end HodgeAtoms.Stack
