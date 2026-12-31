module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

public section

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

/-- Bijectivity of left cup product descends from complex to rational coefficients. -/
@[blueprint "rational_singular_cup_bijective_of_complex"]
theorem rationalSingularCup_bijective_of_complex (T : TopCat.{0})
    (hfin : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n))
    (p q r : ℕ) (h : p + q = r)
    (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (hc : Function.Bijective (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
      p q r h (rationalToComplexCohomology T p a))) :
    Function.Bijective (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
      p q r h a) := by
  subst r
  let HQ (n : ℕ) := ↥(T.singularCohomology (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
    (ModuleCat.of ℚ (ULift.{0} ℚ)) n)
  let HC (n : ℕ) := ↥(T.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
    (ModuleCat.of ℂ (ULift.{0} ℂ)) n)
  let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n => ((rationalToComplexBettiCoefficients T).1.2.1 n).hom
  let eQ := singularCohomologyULiftEquiv ℚ T
  let eC := singularCohomologyULiftEquiv ℂ T
  let LQ := T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom p q (p + q) rfl a
  let LC := T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
    (rationalToComplexCohomology T p a)
  let gQ : HQ q →ₗ[ℚ] HQ (p + q) :=
    (eQ (p + q)).symm.toLinearMap.comp (LQ.comp (eQ q).toLinearMap)
  let gC : HC q →ₗ[ℂ] HC (p + q) :=
    (eC (p + q)).symm.toLinearMap.comp (LC.comp (eC q).toLinearMap)
  have coeff (n : ℕ) (x : HQ n) :
      rationalToComplexCohomology T n (eQ n x) = eC n (j n x) := by
    have hcoeff (z : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n) :
        rationalToComplexCohomology T n z = eC n (j n ((eQ n).symm z)) := by
      dsimp only [eQ, eC]
      rw [rationalToComplexCohomology.eq_def, singularCohomologyULiftEquiv.eq_def,
        singularCohomologyULiftEquiv.eq_def]
      exact Eq.refl _
    rw [hcoeff, LinearEquiv.symm_apply_apply]
  have comm (x : HQ q) : j (p + q) (gQ x) = gC (j q x) := by
    apply (eC (p + q)).injective
    rw [← coeff]
    simp only [gQ, gC, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, ← coeff]
    dsimp only [LQ, LC]
    rw [rationalToComplexCohomology_apply, rationalToComplexCohomology_apply,
      rationalToComplexCohomology_apply]
    exact singularCoefficientChange_cup T (algebraMap ℚ ℂ) p q a (eQ q x)
  have he (n : ℕ) : ∃ e : (ℂ ⊗[ℚ] HQ n) ≃ₗ[ℂ] HC n,
      e.toLinearMap = (j n).liftBaseChange ℂ :=
    (finiteComparison_rationalToComplexCoefficients T hfin n).1
  obtain ⟨u, hu⟩ := he q
  obtain ⟨v, hv⟩ := he (p + q)
  have hs : v.toLinearMap.comp (gQ.baseChange ℂ) = gC.comp u.toLinearMap := by
    rw [hu, hv]
    apply TensorProduct.AlgebraTensorModule.ext
    intro z x
    change (j (p + q)).liftBaseChange ℂ (gQ.baseChange ℂ (z ⊗ₜ[ℚ] x)) =
      gC ((j q).liftBaseChange ℂ (z ⊗ₜ[ℚ] x))
    rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul, map_smul, comm]
  have hb : Function.Bijective gC :=
    (eC (p + q)).symm.bijective.comp (hc.comp (eC q).bijective)
  have hb' : Function.Bijective (gQ.baseChange ℂ) := by
    apply (Function.Bijective.of_comp_iff' v.bijective _).mp
    change Function.Bijective (v.toLinearMap.comp (gQ.baseChange ℂ))
    rw [hs]
    exact hb.comp u.bijective
  have hq : Function.Bijective gQ :=
    (LinearMap.baseChange_bijective_iff ℚ (HQ q)).mp hb'
  exact (Function.Bijective.of_comp_iff LQ (eQ q).bijective).mp
    ((Function.Bijective.of_comp_iff' (eQ (p + q)).symm.bijective _).mp hq)

end HodgeAtoms
