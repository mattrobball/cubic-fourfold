module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.master_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.master_bulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_subgroup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.unit_reindex
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api

import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Restricted sequences of all geometric tangent coefficients, allowing
arbitrary homogeneous bases containing the unit and all bulk monomials. -/
theorem master_tangent_sequence_poles
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    let F := ComplexPoint X.over
    let D := fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F
    (∀ a : ℤ → BorelCohomologyRing F ℂ, (Function.support a).Finite →
      ∃ v p c, FixedDivisorBorelPartialFractionPresentation F D v p c ∧
        (∀ j ∈ c.support, (j : ℕ) ≤ 0) ∧ BorelLoopExpansionAtInfinity F ℂ v a) →
    ∀ (ω : AmpleRealDivisorClass W.scheme),
      letI : Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap) :=
        effectiveCurveAntidiagonal W.structureMap ω
      ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs W pairing cor →
        ∀ (N : ℕ) (b : Module.Basis (Fin N) (Polynomial ℂ) H) (k : Fin N → ℕ),
          (∃ j, b j = 1) → (∀ j q, q ≠ k j → (b j) q = 0) →
          let odd := fun j => decide (k j % 2 = 1)
          let bulk := fun j : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex j).2) •
            b (ofLex j).1
          ∀ p d m, ∃ v, FixedDivisorBorelPartialFractions F D v ∧
            BorelLoopExpansionAtInfinity F ℂ v (fun i =>
              (masterBorelRestriction (R := ℂ) X.over I g
                (show H from fundamentalSolutionTangentCoefficient pairing bulk (fun j => odd (ofLex j).1)
                  cor b odd p d m i)).1) := by
  intro W
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) := masterTarget_continuousSMul g
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  let : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  let := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  intro F D hfin ω
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses W.structureMap) :=
    effectiveCurveAntidiagonal W.structureMap ω
  intro pairing cor hin
  let lam := borelLambda (ComplexPoint W.over) ℂ
  let res := masterBorelRestriction (R := ℂ) X.over I g
  let ρ : H →ₐ[ℂ] BorelCohomologyRing F ℂ := (AlgHom.fst ℂ _ _).comp res
  have hl : ρ lam = borelLambda F ℂ := by
    change (res lam).1 = _
    unfold res lam
    refine (congrArg Prod.fst
      (masterBorelRestriction_apply (R := ℂ) X.over I g (borelLambda (ComplexPoint W.over) ℂ))).trans ?_
    exact borelCohomologyRingPullback_lambda (R := ℂ) (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (coprod.inl ≫ coprod.inl)
        (iF := g.infinityComponent) (by simp))
  intro N b k hu hh odd bulk p d m
  have hρ (a : Polynomial ℂ) (x : H) : ρ (a • x) = Polynomial.aeval (borelLambda F ℂ) a * ρ x := by
    change ρ (Polynomial.aeval lam a * x) = _
    rw [map_mul, ← Polynomial.aeval_algHom_apply, hl]
  obtain ⟨B, hB, _, _⟩ := base_pole_subgroup F ρ.toRingHom.toAddMonoidHom hρ
  apply (hB (fundamentalSolutionTangentCoefficient pairing bulk (fun j => odd (ofLex j).1)
    cor b odd p d m)).mp
  refine geometric_tangent_mem_of_unit_first W pairing cor B ?_ N b k hu hh p d m
  intro L φ degree hunit hhom q e w
  have hof (j) : ∃ x : (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint W.over) (degree j) : Type),
      φ j = DirectSum.of (fun t : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W.over) t : Type)) (degree j) x := by
    refine ⟨(φ j) (degree j), DFinsupp.ext fun t => ?_⟩
    by_cases ht : t = degree j
    · subst t
      simp [DirectSum.of_apply]
    · rw [hhom j t ht, DirectSum.of_apply, dif_neg (Ne.symm ht)]
  apply (hB _).mpr
  exact master_base_pole_of_empty_bulk X I g ω L degree φ hof pairing cor hin F
    ρ.toRingHom.toAddMonoidHom hρ (fun a j =>
      master_empty_bulk_poles X I r hr hcodim g hfin ω pairing cor hin L degree φ
        hunit hhom a (φ j) _) q e w

end HodgeAtoms
