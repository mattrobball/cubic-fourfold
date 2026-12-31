module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.dense_open_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.stack_points_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_zero_of_not_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_degree_div_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coefficient at `V` of the pushforward of the principal divisor is zero: the reduced
image of `MW₁` in `M₂` has dimension at most `k`, since `M₂` is integral of dimension `k`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_zero"]
theorem genericFibre_coefficient_eq_zero {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack) :
    ∀ (r : (substackFunctionField (StackOver.ofAlgSpace M₁) MW₁)ˣ)
      (V : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      cyclePushforward hM₁ hM₂ gStack hg_proper k
        (cyclePushforward
          ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
            νM₁.sourceWhole.isFiniteType⟩
          hM₁
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
          (normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁) k
          (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)) V = 0 := by
  classical
  intro r V
  by_cases hd : DenseRange (Points.map g.left.hom)
  · obtain ⟨R, F, e, hF_int, _, hF_proper⟩ :=
      normalization_genericFibre_scheme k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
        hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
        hg_eq hg_proper hd
    let : IsIntegral F := hF_int
    obtain ⟨φ⟩ := genericFibre_fieldIso k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
      hg_eq hg_proper R F e hF_proper
    let c := yoneda.preimage (e.hom ≫ R.toBase)
    haveI : IsProper c := hF_proper
    haveI : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
    haveI : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
    have hcoeff := genericFibre_coefficient_eq_degree k hk M₁ M₂ hM₁ hM₂ hM₂_int
      B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
      hg_eq hg_proper hd R F e hF_proper φ r V
    have hdegree : AlgebraicGeometry.AlgebraicCycle.degree c
          (TauCeti.AlgebraicGeometry.AlgebraicCycle.div
            (Units.map φ.toMonoidHom r)) = 0 :=
      genericFibre_degree_div_eq_zero c hF_proper _
    rw [hcoeff, hdegree]
    norm_num
  · exact genericFibre_coefficient_eq_zero_of_not_dense k hk M₁ M₂ hM₁ hM₂ hM₂_int
      B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
      hg_eq hg_proper hd r V

end HodgeAtoms.Stack
