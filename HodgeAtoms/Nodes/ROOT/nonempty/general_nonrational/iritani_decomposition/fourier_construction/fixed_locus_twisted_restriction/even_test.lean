module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg_parity

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

/-- A localized algebraic cycle only pairs with the even part of a
polynomial test. Applying cohomological parity leaves the value unchanged. -/
theorem bigJFixed_even_test (B : FppfSliceStack S) :
    let X := StackOver.ofSlice B.val B.property.1 B.property.2
    ∀ (dm : IsSeparatedDMFiniteType X) (proper : dmFiniteTypeProperStacks.IsProperStack X)
      {U : Over (AlgSpace.ofScheme.obj S)} (pi : StackOver.Hom X (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack X dm.1 dm.2.1 dm.2.2 U.left pi.left)
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (x : LocalizedEquivariantChow (trivialEquivariantDMStack B dm 1)),
    let A := complexAlgebraicSpaceRealization.obj U
    let z := localizedTrivialActionBettiCycleClass 1 B dm proper pi hc coeff x
    ∀ P : Polynomial (OrdinaryCohomologyRing A ℂ),
    bigJFixed_componentScalar A z (P.map (ordinaryCohomologyParity A).toRingEquiv.toRingHom) =
      bigJFixed_componentScalar A z P := by
  intro X dm proper U pi hc coeff x A z P
  have hBettiOdd : ∀ (w : LocalizedEquivariantChow
        (trivialEquivariantDMStack B dm 1)) (v : ℕ), Odd v →
      (localizedTrivialActionBettiCycleClass 1 B dm proper pi hc coeff w) v = 0 := by
    intro w v hv
    have haddcomp2 : ∀ (u₁ u₂ : DirectSum ℕ (fun v => LaurentPolynomial ℂ ⊗[ℚ]
          (AlgebraicTopology.Singular.Homology ℚ (complexAlgebraicSpaceRealization.obj U) v : Type))) (w : ℕ),
        (u₁ + u₂) w = u₁ w + u₂ w :=
      fun u₁ u₂ w => DirectSum.add_apply u₁ u₂ w
    have hsmulcomp2 : ∀ (s : LaurentPolynomial ℂ) (u : DirectSum ℕ (fun v =>
          LaurentPolynomial ℂ ⊗[ℚ]
          (AlgebraicTopology.Singular.Homology ℚ (complexAlgebraicSpaceRealization.obj U) v : Type))) (w : ℕ),
        (s • u) w = s • u w :=
      fun s u w => DirectSum.smul_apply s u w
    have hwmem : w ∈ Submodule.span (Localization (equivariantChowDenominators.{0} 1))
        (Set.range fun p : LocalizedTrivialActionBettiIndex 1 B =>
          localizedHomogeneousChowClass (trivialEquivariantDMStack B dm 1)
            (p.2.1 : ℤ)
            (trivialEquivariantChowLift 1 B dm p.1.2 p.2.1 p.2.2)) := by
      rw [localizedTrivialActionBettiGeneration 1 B dm proper]
      exact Submodule.mem_top
    induction hwmem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, rfl⟩ := hw
      dsimp only
      rw [localizedTrivialActionBettiCycleClass_lift 1 B dm proper pi hc
        coeff p.1.2 p.2.1 p.2.2]
      have hvne : v ≠ 2 * p.2.1 := by
        obtain ⟨t, ht⟩ := hv
        omega
      exact DirectSum.of_eq_of_ne _ _ _ hvne
    | zero => simp
    | add x y _hx _hy ihx ihy =>
      rw [map_add, haddcomp2, ihx, ihy, add_zero]
    | smul a x _hx ihx =>
      rw [localizedTrivialActionBettiCycleClass_smul 1 B dm proper pi hc
        coeff a x, hsmulcomp2, ihx, smul_zero]
  let θ := (ordinaryCohomologyParity A).toRingEquiv.toRingHom
  have even (v : ℕ) (hv : Even v) (a : OrdinaryCohomologyRing A ℂ) :
      (ordinaryCohomologyParity A a) v = a v := by
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero]
    | add y z hy hz => rw [map_add, DirectSum.add_apply, hy, hz, DirectSum.add_apply]
    | of n a =>
      rw [ordinaryCohomologyParity_of]
      by_cases h : v = n
      · subst n
        rw [hv.neg_one_pow, one_smul]
      · rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ h, smul_zero]
  have zero : bigJFixed_componentScalar A z (P.map θ - P) = 0 := by
    apply bigJFixed_componentScalar_eq_zero_of A z _ (hBettiOdd x)
    intro v l hv
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, DirectSum.sub_apply]
    exact sub_eq_zero.mpr (even v hv _)
  have add := (bigJFixed_component_polynomial A z).1 (P.map θ - P) P
  rw [sub_add_cancel, zero, zero_add] at add
  exact add

end HodgeAtoms
