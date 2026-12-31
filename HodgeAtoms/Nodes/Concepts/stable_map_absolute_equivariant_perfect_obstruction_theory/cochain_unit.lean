module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_inverse.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.section
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.term
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.marking.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- The termwise unit law induces the derived unit law. -/
theorem linearizedCochainUnit
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {K : DerivedCategory (DifferentialStackModules X)}
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (C.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (C.d n (n + 1)))
    (e : DerivedCategory.Q.obj C ≅ K) :
    let θ := linearizedCochainDescentIso hX a hG hT C lin diff e
    (dmStackDerivedPullback a.unitMap hG hX).mapIso θ =
      actionGroupoidUnitIso S G hX a K hG (smallEtaleHasDerivedCategory _) := by
  intro θ
  let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X :=
    groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
  let θQ := linearizedCochainDescentIso hX a hG hT C lin diff (Iso.refl _)
  have hm : θ = (dmStackDerivedPullback p hX hG).mapIso e.symm ≪≫
        θQ ≪≫ (dmStackDerivedPullback a.smul hX hG).mapIso e :=
    Iso.ext (linearizedCochainDescentIso_marking hX a hG hT C lin diff e)
  obtain ⟨j, hj, hc⟩ := dmCochainLinearizationInverse hX a hG hT C lin diff
  rw [actionGroupoidUnitIso_eq, hm]
  refine dmDerivedUnitIso_conj hX hG a.unitMap_snd a.one_smul e.symm θQ ?_
  refine dmCochainUnitOfSections hX hG a.unitMap_snd a.one_smul C θQ j hc fun n => ?_
  have h := moduleInverseUnitEquation hX a hG (lin n).lin (lin n).unit
  rw [hj n] at h
  exact h

end HodgeAtoms
