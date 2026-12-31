module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison

public section

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

/-- Bijectivity of left cup product extends from rational to complex coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_complex_bijective"]
theorem complexSingularCup_bijective_of_rational (T : TopCat.{0})
    (hfin : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n))
    (p q r : ℕ) (h : p + q = r)
    (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (hq : Function.Bijective (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
      (λ_ (ModuleCat.of ℚ ℚ)).hom p q r h a)) :
    Function.Bijective (T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
      (λ_ (ModuleCat.of ℂ ℂ)).hom p q r h (rationalToComplexCohomology T p a)) := by
  subst r
  let HQ (n : ℕ) := ↥(T.singularCohomology (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
    (ModuleCat.of ℚ (ULift.{0} ℚ)) n)
  let HC (n : ℕ) := ↥(T.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
    (ModuleCat.of ℂ (ULift.{0} ℂ)) n)
  let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n => ((rationalToComplexBettiCoefficients T).1.2.1 n).hom
  let eQ := singularCohomologyULiftEquiv ℚ T
  let eC := singularCohomologyULiftEquiv ℂ T
  let LQ := T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
    p q (p + q) rfl a
  let LC := T.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
    p q (p + q) rfl (rationalToComplexCohomology T p a)
  let gQ : HQ q →ₗ[ℚ] HQ (p + q) :=
    (eQ (p + q)).symm.toLinearMap.comp (LQ.comp (eQ q).toLinearMap)
  let gC : HC q →ₗ[ℂ] HC (p + q) :=
    (eC (p + q)).symm.toLinearMap.comp (LC.comp (eC q).toLinearMap)
  have coeff (n : ℕ) (x : HQ n) :
      rationalToComplexCohomology T n (eQ n x) = eC n (j n x) := by
    show rationalToComplexCohomology T n (singularCohomologyULiftEquiv ℚ T n x) =
      singularCohomologyULiftEquiv ℂ T n
        (((rationalToComplexBettiCoefficients T).1.2.1 n).hom x)
    rw [rationalToComplexCohomology_apply,
      (rationalToComplexBettiCoefficients T).2.2.1 n]
    simp only [singularCohomologyULiftEquiv_apply, ModuleCat.comp_apply, Functor.mapIso_inv,
      Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map,
      ModuleCat.restrictScalars.map_apply]
    refine Eq.trans ?_ (singularCohomologyULiftEquiv_apply ℂ T n
      (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 n).hom x)).symm
    congr 1
    congr 1
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id, CategoryTheory.ConcreteCategory.id_apply]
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
  have hbQ : Function.Bijective gQ :=
    (eQ (p + q)).symm.bijective.comp (hq.comp (eQ q).bijective)
  have hb' : Function.Bijective (gQ.baseChange ℂ) := by
    let e := LinearEquiv.ofBijective gQ hbQ
    have h1 := (e.baseChange ℚ ℂ _ _).bijective
    exact h1
  have hbC : Function.Bijective gC := by
    apply (Function.Bijective.of_comp_iff gC u.bijective).mp
    change Function.Bijective (gC.comp u.toLinearMap)
    rw [← hs]
    exact v.bijective.comp hb'
  exact (Function.Bijective.of_comp_iff LC (eC q).bijective).mp
    ((Function.Bijective.of_comp_iff' (eC (p + q)).symm.bijective _).mp hbC)

end HodgeAtoms
