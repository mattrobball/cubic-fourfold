module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.affine_evaluation.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.ringed_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.adjoint_model
public section
open CategoryTheory.Sheaf
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Choose the adjoint with its two-term bounds before introducing any action faces. -/
theorem exists_affineCoinducedMap
    {X U : StackInGroupoids.{0}} (p a : StackInGroupoids.Hom U X)
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford U)
    (D : CochainComplex (DifferentialStackModules X) ℤ)
    (K : DerivedCategory (DifferentialStackModules X))
    (e : DerivedCategory.Q.obj D ≅ K)
    (k : (@dmStackDerivedPullback X U p hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory U)).obj K ⟶ (@dmStackDerivedPullback X U a hX hG (smallEtaleHasDerivedCategory X)
      (smallEtaleHasDerivedCategory U)).obj K)
    (hf : IsRepresentableWith affineOverTest p)
    (hD : ∀ i, (D.X i).IsQuasicoherent)
    [D.IsStrictlyGE (-1)] [D.IsStrictlyLE 0] :
    ∃ (J : CochainComplex (DifferentialStackModules X) ℤ) (h : K ⟶ DerivedCategory.Q.obj J),
      (∀ i, (J.X i).IsQuasicoherent) ∧ J.IsStrictlyGE (-1) ∧ J.IsStrictlyLE 0 ∧
      IsAffineCoinducedMap p a hX hG D K e k J h := by
  have hh := actionCoinductionAdjointOfAffine p a hX hG hf D hD e
    (coinductionRingedToposMap p a hX hG K k)
  refine hh.2.2.2.elim fun h he => ?_
  refine ⟨_, h, hh.1, hh.2.1, hh.2.2.1, ?_⟩
  unfold IsAffineCoinducedMap
  exact ⟨rfl, h, HEq.rfl, he⟩

end HodgeAtoms
