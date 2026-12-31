module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import Mathlib.RingTheory.Localization.FractionRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart_s2_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart_s2_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step S2 of flat_pullback_normalized_divisor_component_vertical_chart: a point of the closed chart of D over the E-chart point, generic in its component, obtained from the fibre-product equivalence and the fact that an etale chart has no specializations in a fibre. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart_s2"]
theorem flat_pullback_normalized_divisor_component_vertical_chart_s2
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) ν.source.X)
    (hqEt : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (θ : U ⟶ V)
    (r : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (heθ : (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q) ≅
      schemeStackMap θ)
    (hcompatθ : (r ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left))) ≅
      (r ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ q)))
    (ZU : Scheme.{u}) (jU : ZU ⟶ U) (zU : ZU)
    (ZV : Scheme.{u}) (jV : ZV ⟶ V) (hClosedV : AlgebraicGeometry.IsClosedImmersion jV)
    (eV : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZV).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver ν.source D.W).left q))
    (hCompatV : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZV).toSchPseudofunctor.obj S),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver ν.source D.W).left q).app S).toFunctor.obj
              ((eV.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ jV)
    (pZV : StackInGroupoids.Hom (schemeStack ZV) D.W.toStack)
    (hS1 : ∃ ηD : dmFiniteTypeProperStacks.points D.W.toStack,
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology D.W.toStack
      IsGenericPoint ηD Set.univ) ∧
      StackPoints.ofScheme q (θ (jU zU)) =
        stackPointsMap (ClosedSubstack.inclusionOver ν.source D.W).left ηD)
    : ∃ zV : ZV, jV zV = θ (jU zU) ∧ ∃ C ∈ irreducibleComponents ZV, IsGenericPoint zV C := by
  classical
  obtain ⟨ηD, hηgen, hηeq⟩ := hS1
  have ht := IntegralSubstack.closed_chart_atlas_fst ν.source D.W V q hqEt hqSurj ZV eV
  obtain ⟨zV, hjV, htzV⟩ :=
    flat_pullback_normalized_divisor_component_vertical_chart_s2_point ν.source D V q ZV jV
      eV hCompatV (θ (jU zU)) ηD hηeq
  have hgenV : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack ZV
        (eV.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (ClosedSubstack.inclusionOver ν.source D.W).left q)) zV) Set.univ := by
    rw [htzV]
    exact hηgen
  obtain ⟨C, hC, hzgen⟩ :=
    flat_pullback_normalized_divisor_component_vertical_chart_s2_generic ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩
      D ZV _ ht.1 ht.2 zV hgenV
  exact ⟨zV, hjV, C, hC, hzgen⟩

end HodgeAtoms.Stack
