module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.Order.Int.ConditionallyCompleteOrder


@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The generic-component lengths at `a` and `b` agree when each point has the same
image in `X` as a scheme point mapping to the generic point of `Z`. -/
@[blueprint "dm_closed_substack_atlas_length_unique"]
theorem closedSubstack_atlasLength_unique
    {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (Z : IntegralClosedSubstack X)
    (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
    (p : StackInGroupoids.Hom (schemeStack A) W.toStack)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (a : A) (ha : a ∈ genericPoints A)
    (hImageA : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (W.inclusionOver X).left) a))
    (C' : Scheme.{u}) (hC' : IsLocallyNoetherian C')
    (q : StackInGroupoids.Hom (schemeStack C') W.toStack)
    (hqe : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqs : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (b : C') (hb : b ∈ genericPoints C')
    (hImageC : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X C' (q.vcomp (W.inclusionOver X).left) b)) :
    ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) =
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle C' hC') b : ℚ) := by
  classical
  obtain ⟨T₁, t₁, x₁, hGeneric₁, hWitness₁⟩ := hImageA
  obtain ⟨T₂, t₂, x₂, hGeneric₂, hWitness₂⟩ := hImageC
  have hGenericEq : StackPoints.ofScheme t₁ x₁ = StackPoints.ofScheme t₂ x₂ :=
    integralSubstack_genericPoint_eq X Z t₁ x₁ hGeneric₁ t₂ x₂ hGeneric₂
  have hWitness₁' : StackPoints.ofScheme (t₁.vcomp (Z.W.inclusionOver X).left) x₁ =
      StackPoints.ofScheme (p.vcomp (W.inclusionOver X).left) a := by
    exact hWitness₁
  have hWitness₂' : StackPoints.ofScheme (t₂.vcomp (Z.W.inclusionOver X).left) x₂ =
      StackPoints.ofScheme (q.vcomp (W.inclusionOver X).left) b := by
    exact hWitness₂
  have hMap₁ : Z.W.pointsMap (StackPoints.ofScheme t₁ x₁) =
      StackPoints.ofScheme (t₁.vcomp (Z.W.inclusionOver X).left) x₁ := rfl
  have hMap₂ : Z.W.pointsMap (StackPoints.ofScheme t₂ x₂) =
      StackPoints.ofScheme (t₂.vcomp (Z.W.inclusionOver X).left) x₂ := rfl
  have hImage₁ : Z.W.pointsMap (StackPoints.ofScheme t₁ x₁) =
      StackPoints.ofScheme (p.vcomp (W.inclusionOver X).left) a :=
    hMap₁.trans hWitness₁'
  have hImage₂ : Z.W.pointsMap (StackPoints.ofScheme t₂ x₂) =
      StackPoints.ofScheme (q.vcomp (W.inclusionOver X).left) b :=
    hMap₂.trans hWitness₂'
  have hxy : StackPoints.ofScheme p a = StackPoints.ofScheme q b := by
    have hpMap : W.pointsMap (StackPoints.ofScheme p a) =
        StackPoints.ofScheme (p.vcomp (W.inclusionOver X).left) a := rfl
    have hqMap : W.pointsMap (StackPoints.ofScheme q b) =
        StackPoints.ofScheme (q.vcomp (W.inclusionOver X).left) b := rfl
    have hp : W.pointsMap (StackPoints.ofScheme p a) =
        Z.W.pointsMap (StackPoints.ofScheme t₁ x₁) := by
      exact hpMap.trans hImage₁.symm
    have hq : W.pointsMap (StackPoints.ofScheme q b) =
        Z.W.pointsMap (StackPoints.ofScheme t₂ x₂) := by
      exact hqMap.trans hImage₂.symm
    apply W.pointsMap_injective
    exact hp.trans ((congrArg Z.W.pointsMap hGenericEq).trans hq.symm)
  obtain ⟨D, u, v, c, r, hue, hve, huca, hvcb, _, _⟩ :=
    pointedEtaleChartRefinement p q hpe hqe a b hxy
  have hcoefA : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a =
      ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, ha]
  have hcoefC : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle C' hC') b =
      ((Module.length (C'.presheaf.stalk b) (C'.presheaf.stalk b)).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hb]
  have hlenA := etaleStalkLengthInvariant u hue c a huca
  have hlenC := etaleStalkLengthInvariant v hve c b hvcb
  rw [hcoefA, hcoefC, hlenA.symm.trans hlenC]

end HodgeAtoms.Stack
