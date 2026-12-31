module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normal_open_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_norm_pushforward
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_generic_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.RestrictedSection
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Lift an étale chart at a normal point over the generic point of the image.
The ideal cutting out the closed substack on the chart still cuts out the reduced
closed point on the lifted local scheme. -/
theorem section_case_normalized_chart
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u}) [IsIntegral U_int] [IsLocallyNoetherian U_int]
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (u_s : U_int) [IsIntegrallyClosed (U_int.presheaf.stalk u_s)]
    (Z : ClosedSubstack X.X) (J : U_int.IdealSheafData)
    (hJ : ∀ (S : Scheme.{u}) (f : S ⟶ U_int),
      (∃ g : S ⟶ J.subscheme, g ≫ J.subschemeι = f) ↔
        Z.objects.prop ⟨op S⟩
          (((q_int.vcomp (V₀.W.inclusionOver X).left).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩))
    (hmax : IsLocalRing.maximalIdeal (U_int.presheaf.stalk u_s) = J.stalkIdeal u_s)
    (V_s : IntegralClosedSubstack X) (hVs_le : V_s.W ≤ V₀.W)
    (k : ℤ) (hVs_dim : V_s.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hVs_gen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (V₀.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_int q_int u_s))
      (Set.range V_s.W.pointsMap)) :
    ∃ (D_s : IntegralClosedSubstack a.source)
      (hDs_dim : D_s.dimension = WithBot.some (Int.toNat k : ℕ∞)),
      (∃ (c : sectionOrderChartEtale X V₀ a D_s) (I : c.U.IdealSheafData),
        (J.stalkIdeal u_s ≠ ⊥ → I ≠ ⊥) ∧
        I.stalkIdeal c.u = IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u) ∧
        ∀ (S : Scheme.{u}) (f : S ⟶ c.U), I ≤ f.ker ↔
          Z.objects.prop ⟨op S⟩
            ((((c.p.vcomp a.nu.left).vcomp (V₀.W.inclusionOver X).left).app
              ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) ∧
      (∀ (D : IntegralClosedSubstack a.source),
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        (∀ (T : Scheme.{u}) (x : D.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
          V_s.W.objects.prop ⟨op T⟩
            ((((D.W.inclusionOver a.source).left.vcomp
              (a.nu.left.vcomp (V₀.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj x)) →
        D = D_s) ∧
      cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
        ⟨V₀.isDeligneMumford, V₀.isSeparated, V₀.isFiniteType⟩
        (show a.source.toOver ⟶ X.toOver from a.nu ≫ ClosedSubstack.inclusionOver X V₀.W)
        (normalization_pushforward_proper X V₀ a)
        k (Finsupp.single ⟨D_s, hDs_dim, hk⟩ 1) =
        Finsupp.single ⟨V_s, hVs_dim, hk⟩ 1 := by
  classical
  obtain ⟨U, hU, hN, π, _, p, hp, O, hcart, hu, hiso⟩ :=
    normalization_baseChange_isIso_around_integrallyClosed_point X V₀ a U_int q_int hq_int u_s
  obtain ⟨D, hd, hgen, huniq, hpush⟩ :=
    section_case_norm_pushforward X V₀ a U_int q_int hq_int U π p hcart O hiso u_s hu
      V_s hVs_le k hVs_dim hk hVs_gen
  refine ⟨D, hd, ?_, huniq, hpush⟩
  let y : (π ⁻¹ᵁ O : U.Opens) := inv (π ∣_ O) ⟨u_s, hu⟩
  let x : U := (π ⁻¹ᵁ O).ι y
  have hx : π x = u_s := by
    change (inv (π ∣_ O) ≫ (π ⁻¹ᵁ O).ι ≫ π) ⟨u_s, hu⟩ = u_s
    rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    rfl
  obtain ⟨T, t, z, hz, he⟩ := (isSubstackGenericPointImage_iff a.source.X D.W _).mp
    (isSubstackGenericPointImage_of_isGenericPoint_range_pointsMap D _ hgen)
  let c := mkSectionOrderChartEtale X V₀ a D U p hp hU hN x ⟨T, t, z, hz, he.symm⟩
  have : IsIso (π.stalkMap x) := HodgeAtoms.isIso_stalkMap_of_isIso_restrict π O y
  refine ⟨c, J.comap π, ?_, ?_, ?_⟩
  · intro hJne hbot
    change J.comap π = (⊥ : U.IdealSheafData) at hbot
    have heq : (J.comap π).stalkIdeal x = ⊥ := by
      rw [hbot, Scheme.IdealSheafData.stalkIdeal_bot]
    rw [Scheme.IdealSheafData.stalkIdeal_comap,
      Ideal.map_eq_bot_iff_of_injective (f := (π.stalkMap x).hom)
        (ConcreteCategory.bijective_of_isIso (π.stalkMap x)).injective] at heq
    rw [hx] at heq
    exact hJne heq
  · change (J.comap π).stalkIdeal x = IsLocalRing.maximalIdeal (U.presheaf.stalk x)
    have hm : J.stalkIdeal (π x) = IsLocalRing.maximalIdeal (U_int.presheaf.stalk (π x)) := by
      rw [hx, hmax]
    rw [Scheme.IdealSheafData.stalkIdeal_comap, hm]
    exact IsLocalRing.map_maximalIdeal_of_surjective (π.stalkMap x).hom
      (ConcreteCategory.bijective_of_isIso (π.stalkMap x)).surjective
  · intro S
    change ∀ f : S ⟶ U, J.comap π ≤ f.ker ↔ Z.objects.prop ⟨op S⟩
      ((((p.vcomp a.nu.left).vcomp (V₀.W.inclusionOver X).left).app
        ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)
    intro f
    have hker := Stacks.Chow.ker_le_ker_iff_exists_comp_eq J.subschemeι (f ≫ π)
    rw [Scheme.IdealSheafData.ker_subschemeι] at hker
    rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, hker, hJ]
    obtain ⟨cell⟩ := hcart.twoCell
    rw [HodgeAtoms.schemeStackMap_def] at cell
    let e := ((V₀.W.inclusionOver X).left.app ⟨op S⟩).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op S⟩)).app ⟨⟨f⟩⟩)
    have hZ := Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
    exact ⟨hZ.of_iso e.symm, hZ.of_iso e⟩

end HodgeAtoms.Stack
