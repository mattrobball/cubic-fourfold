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

/-- Lift a Chow input with trivial action, apply the moving correction and descendants,
then pair its localized Betti class with the insertions. -/
theorem bigJFixed_fixedFunctional (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap corr : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack G hG 1)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) d) (i : ℤ) :
    ∃ v : rationalChowGroup (Base(G)).X i →ₗ[ℚ] Laur, ∀ ξ,
      v ξ = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
        (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
          (cap (corr (localizedHomogeneousChowClass (trivialEquivariantDMStack G hG 1) i
            (trivialEquivariantChowLift 1 G hG hd i ξ))))) p := by
  obtain ⟨P,hP⟩ := bigJFixed_component_linear _ p
  let X := trivialEquivariantDMStack G hG 1
  let L : rationalChowGroup (Base(G)).X i →ₗ[ℚ] EquivariantChowGroup X i :=
    trivialEquivariantChowLift 1 G hG hd i
  let T : equivariantChowTotalModule X →+ LocalizedEquivariantChow X :=
    { toFun := LocalizedEquivariantChow.tmul X 1
      map_zero' := LocalizedEquivariantChow.tmul_zero X 1
      map_add' := LocalizedEquivariantChow.tmul_add X 1 }
  let D := DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i
  let v := P.toAddMonoidHom.comp ((localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff).comp
    (cap.toAddMonoidHom.comp (corr.toAddMonoidHom.comp
      (T.comp (D.toAddMonoidHom.comp L.toAddMonoidHom)))))
  refine ⟨v.toRatLinearMap, fun ξ => ?_⟩
  exact (congrArg (fun t => P (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
    (cap (corr t)))) (localizedHomogeneousChowClass_eq X i (L ξ)).symm).trans (hP _)

end HodgeAtoms
