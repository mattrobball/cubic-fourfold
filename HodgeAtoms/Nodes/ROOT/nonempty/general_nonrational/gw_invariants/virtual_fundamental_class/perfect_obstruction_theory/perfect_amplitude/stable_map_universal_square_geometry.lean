module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.universal_square_base_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api.stable_map_universal_square_comparison_to_extra
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- The stable-map square for `M = M_{0,n}(Y,β)`, `U = M ×_{B_n} C_B`, `Y'` the scheme stack of
`Y` and `Spec ℂ` supplies that `M`, `U`, `Y'` and `Spec ℂ` are each Deligne–Mumford,
the universal curve `π : U → M`, the structure map `h : C_B → Spec ℂ` and an absolute
target lift `F : U → Y'`, with `M` proper finite type over `ℂ`, `π` proper, flat,
of finite presentation, and genus-zero geometric fibres. No Deligne–Mumford
assertion is made for the prestable-curve stacks `B_n` and `C_B`, which are Artin.
The perfect-index and base-change conclusions are separate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stable_map_universal_square_geometry"]
theorem stableMapUniversalSquareGeometryData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
      let S : Scheme := Spec (.of ℂ)
      let moduli := stableMapDMRealization Y n β
      let M := moduli.X
      let U := twoFibreProductStack p q
      let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
      let Y' := schemeStack Y.scheme
      ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
        (hY : IsDeligneMumford Y') (hS : IsDeligneMumford (schemeStack S)),
        ∃ (h : StackInGroupoids.Hom C (schemeStack S))
          (F : StackInGroupoids.Hom U Y'),
          IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack moduli ∧
          dmFiniteTypeProperStacks.IsProperStack moduli ∧
          IsProperStack π ∧
          IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π ∧
          ∀ (k : Type) [Field k] [IsAlgClosed k]
            (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M),
            ∃ (R : SpaceRep π x) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
              (e : R.space ≅ yoneda.obj D),
              e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d)) := by
  refine stableMapUniversalSquareComparisonToExtra
    (P := fun {B C} p q h iU eAbs =>
      cotangentObstructionComparisonBaseDataOnSquare Y n β p q h iU eAbs)
    ?_ (cotangentObstructionComparisonUniversalSquareBaseData Y n β)
  intro B C p q h iU eAbs hP
  rw [cotangentObstructionComparisonBaseDataOnSquare_iff] at hP
  rcases hP with ⟨hM, hU, _, _, _, F, _, _, _, _, _, hc, _, hLift, _⟩
  obtain ⟨_, _, hfin, _, _, hpropM⟩ := stableMapDMRealization_properties.{0} Y n β
  obtain ⟨hproperπ, hflatπ⟩ :=
    nodalSchemeCharts_proper_flat_fp (TauCeti.Stack.twoFiberProduct.fst p q) hU hM hc
  refine ⟨hM, hU, schemeStack_isDeligneMumford Y.scheme,
    schemeStack_isDeligneMumford (Spec (.of ℂ)), h, F, hLift, hfin, hpropM,
    hproperπ, hflatπ, ?_⟩
  exact universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hLift hc

end HodgeAtoms.Stack
