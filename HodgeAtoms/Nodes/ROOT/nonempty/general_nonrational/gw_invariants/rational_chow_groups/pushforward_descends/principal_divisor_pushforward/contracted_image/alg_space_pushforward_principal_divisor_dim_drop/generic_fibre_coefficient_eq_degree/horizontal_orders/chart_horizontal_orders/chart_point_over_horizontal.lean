module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a horizontal divisor `D` of the normalization source and a codimension-one point `x` of
the generic-fibre scheme `F` over its generic point, there is intrinsic-valuation chart data
`U, Z, j, z` for `D` whose chart point `j(z)` lies over the same point of the source as `x`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.chart_point_over_horizontal"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_chartPointOverHorizontal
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
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (D : {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (x : {x : F // Order.coheight x = 1})
    (_ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
      (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
      (Set.range D.1.W.pointsMap)) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
      (Z : Scheme.{u}) (j : Z ⟶ U) (hClosed : AlgebraicGeometry.IsClosedImmersion j)
      (eZ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (ClosedSubstack.inclusionOver νM₁.source D.1.W).left p))
      (hCompat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver νM₁.source D.1.W).left p).app T).toFunctor.obj
              ((eZ.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j)
      (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C),
      dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p (j z) =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) := by
  rename_i hHor
  have hD' : D.1.dimension ≠ ⊥ := by
    simp [D.2.1]
  obtain ⟨U, p, hEt, hSurj⟩ := νM₁.sourceWhole.isDeligneMumford.exists_etale_atlas
  obtain ⟨Z, j, hClosed, eZ, hCompat, z, hGeneric⟩ :=
    exists_closed_atlas_genericPoint νM₁.source D.1 hD' U p hEt hSurj
  refine ⟨U, p, hEt, hSurj, Z, j, hClosed, eZ, hCompat, z, hGeneric, ?_⟩
  have hηgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
      (dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p (j z))
      (Set.range D.1.W.pointsMap) := by
    rw [dmFiniteTypeProperStacks_pointOfScheme]
    exact divisorChartGenericPoint_isGenericPoint νM₁.source D.1 U p hEt hSurj Z j
      hClosed eZ hCompat z hGeneric
  have hSprops : IsDeligneMumford νM₁.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM₁.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM₁.source :=
    ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
      νM₁.sourceWhole.isFiniteType⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points νM₁.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology νM₁.source.X
  have hcl : closure {(dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p (j z) :
        dmFiniteTypeProperStacks.points νM₁.source.X)} =
      closure {((StackPoints.ofObj (X := νM₁.source.X)
        (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) :
        dmFiniteTypeProperStacks.points νM₁.source.X)} :=
    hηgen.def.trans hHor.def.symm
  exact rationalCycleBasisT0 νM₁.source hSprops _ _
    hcl

end HodgeAtoms.Stack
