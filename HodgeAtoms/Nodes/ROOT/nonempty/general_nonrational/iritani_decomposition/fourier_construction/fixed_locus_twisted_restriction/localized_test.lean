module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import HodgeAtoms.Nodes.«def».chow.trivial_equivariant_chow_lift
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

/-- Evaluation on a fixed coarse space is linear over the localized character
ring acting on the Laurent polynomials through character substitution. -/
theorem bigJFixed_localizedTest (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ)) :
    letI : Module Λ Laur := Module.compHom Laur coeff
    ∃ v : LocalizedEquivariantChow (trivialEquivariantDMStack G hG 1) →ₗ[Λ] Laur, ∀ ξ,
      v ξ = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
        (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff ξ) p := by
  let : Module Λ Laur := Module.compHom Laur coeff
  obtain ⟨P, hP⟩ := bigJFixed_component_linear _ p
  let z := localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
  refine ⟨{ toFun := fun x => P (z x)
            map_add' := by intros; rw [map_add, map_add]
            map_smul' := ?_ }, fun x => hP _⟩
  intro a x
  change P (z (a • x)) = coeff a • P (z x)
  rw [show z (a • x) = coeff a • z x from
    localizedTrivialActionBettiCycleClass_smul 1 G hG hproper π hc coeff a x, map_smul]

end HodgeAtoms
