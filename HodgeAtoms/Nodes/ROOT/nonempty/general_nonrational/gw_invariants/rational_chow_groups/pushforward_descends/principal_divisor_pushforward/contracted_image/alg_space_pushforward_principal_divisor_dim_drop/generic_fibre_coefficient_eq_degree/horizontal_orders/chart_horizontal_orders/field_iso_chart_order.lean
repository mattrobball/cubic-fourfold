module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_order

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory WithZero

namespace HodgeAtoms.Stack

universe u

/-- The identification `ψS` of the function field of the whole normalization source with the
function field of the generic-fibre scheme `F` can be chosen chart-compatible on orders: for
every representable étale surjective chart `U` of the source, every point `u` of `U` whose
stalk is a discrete valuation ring, and every codimension-one point `x` of `F` lying over the
same point of the source as `u`, the order of `ψS(s)` at `x` is the `Ring.ordFrac` order of
the chart rational pullback of `s` at `u`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder
    {K : Type u} [Field K]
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
      ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
        (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
        (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
        [IsDomain (U.presheaf.stalk u)]
        [IsDiscreteValuationRing (U.presheaf.stalk u)]
        (x : {x : F // Order.coheight x = 1})
        (_ : dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u =
          (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1))
          (s : (substackFunctionField νM₁.source νM₁.sourceWhole)ˣ),
        (WithZero.unitsWithZeroEquiv
          (Units.map (Ring.ordFrac (U.presheaf.stalk u)).toMonoidHom
            (Units.map
              (chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj
                u).toMonoidHom s))).toAdd =
          F.ord ((Units.map ψS.toMonoidHom s : F.functionFieldˣ) : F.functionField) x.1 := by
  obtain ⟨ψS, θ, hθ, hθgeom⟩ :=
    genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalFieldIso
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁
      g gStack hg_eq hg_proper hg_dense R F e hF_proper
  refine ⟨ψS, ?_⟩
  intro U p hEt hSurj u _ _ x hpt s
  exact genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder
    k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁
    g gStack hg_eq hg_proper hg_dense R F e hF_proper ψS θ hθ hθgeom U p hEt hSurj u x hpt s

end HodgeAtoms.Stack
