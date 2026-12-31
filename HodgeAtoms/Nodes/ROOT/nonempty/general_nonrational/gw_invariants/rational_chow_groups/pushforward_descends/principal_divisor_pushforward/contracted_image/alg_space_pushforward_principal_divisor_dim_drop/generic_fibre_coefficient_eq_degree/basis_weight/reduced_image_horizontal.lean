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
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_whole_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_dimk_eq_whole
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_generic_point_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_image_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For the reduced-image factorisation `r : D ⟶ V₀` of the composite from the
normalization to the target, `V₀` has dimension `k` and equals the given
dimension-`k` substack `V` exactly when a codimension-one point of the generic
fibre projects to the generic point of `D`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal"]
theorem genericFibre_basisWeight_reducedImage_iff_horizontal {K : Type u} [Field K]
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
    (hq : IsProperMorphismDMStacks
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack))
    (D : {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V₀ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (r : StackOver.Hom (D.1.W.toStackOver νM₁.source)
      (V₀.W.toStackOver (StackOver.ofAlgSpace M₂)))
    (hr : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM₁.source D.1)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M₂) V₀) r)
    (hfactor : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V₀.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show D.1.W.toStack.toSchPseudofunctor ⟶ νM₁.source.X.toSchPseudofunctor from
          (D.1.W.inclusionOver νM₁.source).left) ≫
          (show νM₁.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            ((show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack)).left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V₀.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
        {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₀.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    let IsHorizontalPoint (x : {x : F // Order.coheight x = 1})
        (D : {D : IntegralClosedSubstack νM₁.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :=
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
        (Set.range D.1.W.pointsMap)
    (V₀.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k ∧ V₀ = V.1) ↔
      ∃ x, IsHorizontalPoint x D := by
  intro IsHorizontalPoint
  obtain ⟨W₂, hW₂top, hW₂dim, hgBgen, -, huniq⟩ :=
    genericFibre_basisWeight_reducedImage_horizontal_wholeTarget k hk M₁ M₂ hM₂ hM₂_int
      B jB hB_ne hjB_open hjB_dense hB_dim
  obtain ⟨⟨ξ₀, hξ₀gen, hqξ₀gen⟩, hgenImage⟩ :=
    genericFibre_basisWeight_reducedImage_horizontal_genericPointImage k hk M₁ M₂ MW₁ νM₁
      g gStack D V₀ r hfactor hdense
  have hW₂range : Set.range W₂.W.pointsMap = Set.univ :=
    Set.range_eq_univ.mpr (ClosedSubstack.pointsMap_surjective_of_objects_top W₂.W hW₂top)
  constructor
  · intro hLHS
    obtain ⟨hV₀dim, -, hV₀eq⟩ := hLHS
    have hV₀W₂ : V₀ = W₂ :=
      genericFibre_basisWeight_reducedImage_horizontal_dimk_eq_whole k hk M₂ W₂ V₀ hW₂top
        hW₂dim hV₀dim
    have hqξ₀univ : @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
        (stackPointsMap (show StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X from
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
              gStack).left) ξ₀) Set.univ := by
      have h := hqξ₀gen
      rw [hV₀W₂, hW₂range] at h
      exact h
    have hqeq := huniq hqξ₀univ hgBgen
    obtain ⟨x, hx⟩ :=
      genericFibre_basisWeight_reducedImage_horizontal_pointExists k hk M₁ M₂ hM₁ hM₂
        hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
        hg_eq hg_proper hg_dense R F e hF_proper hq D V V₀ r hr hfactor hdense ξ₀ hξ₀gen hqeq
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hxgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
        (Set.range D.1.W.pointsMap) := hx
    have hqIm :=
      genericFibre_basisWeight_reducedImage_horizontal_pointImageEq k hk M₁ M₂ hM₁ hM₂
        hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
        hg_eq hg_proper hg_dense R F e hF_proper hq D V V₀ r hr hfactor hdense x hxgen
    have hgenV₀ := hgenImage _ hxgen
    have hrangeV₀ : Set.range V₀.W.pointsMap = Set.univ := by
      rw [hqIm] at hgenV₀
      exact hgenV₀.symm.trans hgBgen
    have hV₀W₂ : V₀ = W₂ :=
      integralClosedSubstack_eq_of_W_eq
        (integralClosedCarrier_eq_of_pointRange V₀ W₂ (by rw [hrangeV₀, hW₂range]))
    have hVW₂ : V.1 = W₂ :=
      genericFibre_basisWeight_reducedImage_horizontal_dimk_eq_whole k hk M₂ W₂ V.1 hW₂top
        hW₂dim V.2.1
    refine ⟨?_, hk, ?_⟩
    · rw [hV₀W₂]; exact hW₂dim
    · rw [hV₀W₂, hVW₂]

end HodgeAtoms.Stack
