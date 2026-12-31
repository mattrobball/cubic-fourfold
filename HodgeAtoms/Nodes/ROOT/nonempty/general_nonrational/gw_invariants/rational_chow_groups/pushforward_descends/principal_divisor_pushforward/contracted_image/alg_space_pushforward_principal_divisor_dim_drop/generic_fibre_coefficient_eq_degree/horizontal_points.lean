module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_points.projected_coheight_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_points.closure_substack_of_coheight_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_points.projected_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Taking the closure in the normalization embeds the codimension-one points of the
generic fibre among the divisors, with image exactly the horizontal divisors. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_points"]
theorem genericFibre_horizontalPoints {K : Type u} [Field K]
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
    ∃ ι : {x : F // Order.coheight x = 1} ↪ {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∀ x D, IsHorizontalPoint x D ↔ ι x = D := by
  classical
  let p : {x : F // Order.coheight x = 1} → StackPoints νM₁.source.X := fun x =>
    StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1
  have hcoh : ∀ x : {x : F // Order.coheight x = 1},
      @Order.coheight (StackPoints νM₁.source.X)
        (specializationPreorder (StackPoints νM₁.source.X)) (p x) = 1 :=
    genericFibre_projectedCoheightOne k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open
      hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper hg_dense R F e
      hF_proper
  have hex : ∀ x : {x : F // Order.coheight x = 1},
      ∃ D : {D : IntegralClosedSubstack νM₁.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X) (p x)
          (Set.range D.1.W.pointsMap) := fun x =>
    genericFibre_closureSubstackOfCoheightOne k hk (StackOver.ofAlgSpace M₁) MW₁ hMW₁_dim
      νM₁ (p x) (hcoh x)
  choose D hD using hex
  have hinj : Function.Injective D := by
    intro x y hxy
    have hgeny := hD y
    rw [← hxy] at hgeny
    have hcl : closure {p x} = closure {p y} := Eq.trans (hD x) (Eq.symm hgeny)
    have hpp : p x = p y :=
      rationalCycleBasisT0 νM₁.source
        ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
          νM₁.sourceWhole.isFiniteType⟩ (p y) (p x) hcl
    exact genericFibre_projectedInjective k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open
      hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper hg_dense R F e
      hF_proper x y hpp
  refine ⟨⟨D, hinj⟩, ?_⟩
  intro x Dd
  show (@IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X) (p x)
      (Set.range Dd.1.W.pointsMap)) ↔ D x = Dd
  constructor
  · intro hgen
    have hrange : Set.range Dd.1.W.pointsMap = Set.range (D x).1.W.pointsMap :=
      Eq.trans (Eq.symm hgen) (hD x)
    have hW : Dd.1.W = (D x).1.W :=
      HodgeAtoms.Stack.IntegralSubstack.integralClosedCarrier_eq_of_pointRange Dd.1 (D x).1
        hrange
    have hdim : Dd.1.dimension = (D x).1.dimension := by rw [Dd.2.1, (D x).2.1]
    apply Subtype.ext
    generalize hA : (D x).1 = A
    generalize hB : Dd.1 = B
    rw [hA] at hW hdim
    rw [hB] at hW hdim
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := A
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := B
    simp_all
  · intro h
    rw [← h]
    exact hD x

end HodgeAtoms.Stack
