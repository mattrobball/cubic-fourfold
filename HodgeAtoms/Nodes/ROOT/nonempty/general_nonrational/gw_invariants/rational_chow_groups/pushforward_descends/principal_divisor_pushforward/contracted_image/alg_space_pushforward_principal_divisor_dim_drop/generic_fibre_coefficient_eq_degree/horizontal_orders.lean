module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- There is a function-field identification that preserves divisorial orders at all
horizontal divisors and the corresponding points of the generic-fibre scheme. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_orders"]
theorem genericFibre_horizontalOrders {K : Type u} [Field K]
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
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
 :
    let IsHorizontalPoint (x : {x : F // Order.coheight x = 1})
        (D : {D : IntegralClosedSubstack νM₁.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :=
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
        (Set.range D.1.W.pointsMap)
    haveI : IsProper (yoneda.preimage (e.hom ≫ R.toBase)) := hF_proper
    haveI : IsLocallyNoetherian F :=
      LocallyOfFiniteType.isLocallyNoetherian (yoneda.preimage (e.hom ≫ R.toBase))
    ∃ ψ : substackFunctionField (StackOver.ofAlgSpace M₁) MW₁ ≃+* F.functionField,
      ∀ (r : (substackFunctionField (StackOver.ofAlgSpace M₁) MW₁)ˣ) x D,
        IsHorizontalPoint x D →
        principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r D =
          (F.ord ((Units.map ψ.toMonoidHom r : F.functionFieldˣ) : F.functionField) x.1 : ℚ) := by
  haveI : IsLocallyNoetherian F :=
    LocallyOfFiniteType.isLocallyNoetherian (yoneda.preimage (e.hom ≫ R.toBase))
  obtain ⟨ψS, hψS⟩ := genericFibre_horizontalOrders_chartHorizontalOrders k hk M₁ M₂ hM₁ hM₂
    hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
    hg_proper hg_dense R F e hF_proper
  refine ⟨νM₁.fieldIso.trans ψS, ?_⟩
  intro r x D hHor
  rw [coeff_principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁
    r D]
  have h := hψS (Units.map νM₁.fieldIso.toMonoidHom r) x D hHor
  have hunit : Units.map νM₁.fieldIso.symm.toMonoidHom
      (Units.map νM₁.fieldIso.toMonoidHom r) = r := by
    apply Units.ext
    simp
  rw [hunit] at h
  have hmap : Units.map (νM₁.fieldIso.trans ψS).toMonoidHom r =
      Units.map ψS.toMonoidHom (Units.map νM₁.fieldIso.toMonoidHom r) := by
    apply Units.ext
    simp
  rw [hmap]
  exact_mod_cast h

end HodgeAtoms.Stack
