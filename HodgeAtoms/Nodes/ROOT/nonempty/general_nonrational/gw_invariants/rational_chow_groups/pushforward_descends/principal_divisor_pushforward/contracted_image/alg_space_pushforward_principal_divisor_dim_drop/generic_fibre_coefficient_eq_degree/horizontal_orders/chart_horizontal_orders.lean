module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.chart_point_over_horizontal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On the normalization source, passage to the generic fibre over the generic point of `B`
preserves divisorial orders at horizontal divisors: the identification of the function field
of the whole source with the function field of the generic-fibre scheme sends the divisorial
order along `D` to the order at the corresponding codimension-one point of `F`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders {K : Type u} [Field K]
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
    (F : Scheme.{u}) [IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField,
      ∀ (s : (substackFunctionField νM₁.source νM₁.sourceWhole)ˣ)
        (x : {x : F // Order.coheight x = 1})
        (D : {D : IntegralClosedSubstack νM₁.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
          (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
          (Set.range D.1.W.pointsMap) →
        divisorialOrder K (StackOver.ofAlgSpace M₁) MW₁ k hMW₁_dim νM₁ D.1
            (by simpa [D.2.2] using D.2.1)
            (Additive.ofMul (Units.map νM₁.fieldIso.symm.toMonoidHom s)) =
          F.ord ((Units.map ψS.toMonoidHom s : F.functionFieldˣ) : F.functionField) x.1 := by
  obtain ⟨ψS, hψS⟩ := genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder
    k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁
    g gStack hg_eq hg_proper hg_dense R F e hF_proper
  refine ⟨ψS, ?_⟩
  intro s x D hHor
  obtain ⟨U, p, hEt, hSurj, Z, j, hClosed, eZ, hCompat, z, hGeneric, hpt⟩ :=
    genericFibre_horizontalOrders_chartHorizontalOrders_chartPointOverHorizontal
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁
      g gStack hg_eq hg_proper hg_dense R F e hF_proper D x hHor
  have hD' : D.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    simpa [D.2.2] using D.2.1
  let hIndex := integerDimensionIndex (StackOver.ofAlgSpace M₁) νM₁.source MW₁ D.1 k
    hMW₁_dim hD'
  let hLocal := chart_local_dvr K (StackOver.ofAlgSpace M₁) k.toNat MW₁ hIndex.2.1 νM₁ D.1
    hIndex.2.2 U p hEt hSurj Z j hClosed eZ hCompat z hGeneric
  letI : IsDomain (U.presheaf.stalk (j z)) := Classical.choose hLocal
  letI : IsDiscreteValuationRing (U.presheaf.stalk (j z)) := Classical.choose_spec hLocal
  have hψ := hψS U p hEt hSurj (j z) x hpt s
  have hchar := (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M₁) MW₁ k hMW₁_dim
    νM₁ D.1 hD').choose_spec.1 U p hEt hSurj Z j hClosed eZ hCompat z hGeneric
  have hDiv :
      divisorialOrder K (StackOver.ofAlgSpace M₁) MW₁ k hMW₁_dim νM₁ D.1 hD'
          (Additive.ofMul (Units.map νM₁.fieldIso.symm.toMonoidHom s)) =
        (WithZero.unitsWithZeroEquiv
          (Units.map
            (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M₁) MW₁ k hMW₁_dim νM₁
              D.1 hD').choose.toMonoidHom
            (Units.map νM₁.fieldIso.symm.toMonoidHom s))).toAdd := rfl
  have hgoalD : divisorialOrder K (StackOver.ofAlgSpace M₁) MW₁ k hMW₁_dim νM₁ D.1
        (by simpa [D.2.2] using D.2.1)
        (Additive.ofMul (Units.map νM₁.fieldIso.symm.toMonoidHom s)) =
      divisorialOrder K (StackOver.ofAlgSpace M₁) MW₁ k hMW₁_dim νM₁ D.1 hD'
        (Additive.ofMul (Units.map νM₁.fieldIso.symm.toMonoidHom s)) := rfl
  rw [hgoalD, hDiv, hchar, ← hψ]
  congr 1
  congr 1
  apply Units.ext
  show (Ring.ordFrac (U.presheaf.stalk (j z)))
      ((chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (j z))
        (νM₁.fieldIso (νM₁.fieldIso.symm
          (s : substackFunctionField νM₁.source νM₁.sourceWhole)))) =
    (Ring.ordFrac (U.presheaf.stalk (j z)))
      ((chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (j z))
        (s : substackFunctionField νM₁.source νM₁.sourceWhole))
  rw [νM₁.fieldIso.apply_symm_apply]

end HodgeAtoms.Stack
