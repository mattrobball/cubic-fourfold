module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import Mathlib.LinearAlgebra.Dual.Lemmas

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

/-- Rational singular cohomology in degree `d`, as a type. -/
abbrev ratCoh (X : TopCat) (d : ℕ) : Type :=
  ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d)

/-- Complex singular cohomology in degree `d` with `ModuleCat.of ℂ ℂ` coefficients,
as a type. -/
abbrev cplxCoh (X : TopCat) (d : ℕ) : Type :=
  ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)

instance cplxCohRatModule (X : TopCat) (d : ℕ) : Module ℚ (cplxCoh X d) :=
  Module.compHom _ (algebraMap ℚ ℂ)

/-- The rational-to-complex coefficient map as a `ℚ`-linear map: the
`ℚ`-linear version of `rationalToComplexCohomology`. -/
def rationalToComplexLinear (X : TopCat.{0}) (d : ℕ) :
    ratCoh X d →ₗ[ℚ] cplxCoh X d :=
  (rationalToComplexCohomology X d).toRatLinearMap

theorem rationalToComplexLinear_apply (X : TopCat.{0}) (d : ℕ) (a : ratCoh X d) :
    rationalToComplexLinear X d a = rationalToComplexCohomology X d a := by
  simp [rationalToComplexLinear]

theorem rationalToComplexLinear_cup (X : TopCat.{0}) (p q : ℕ)
    (α : ratCoh X p) (β : ratCoh X q) :
    rationalToComplexLinear X (p + q)
        (X.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q (p + q) rfl α β) =
      X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        p q (p + q) rfl (rationalToComplexLinear X p α) (rationalToComplexLinear X q β) := by
  have hj : ∀ (W : TopCat.{0}) (n : ℕ) (x : ratCoh W n),
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ W).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) W).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ W).1).hom).hom x : cplxCoh W n) =
        rationalToComplexLinear W n x :=
    fun W n x => (rationalToComplexCohomology_apply W n x).symm.trans
      (rationalToComplexLinear_apply W n x).symm
  have hh := (rationalToComplex_pullback_cup_unit (𝟙 X)).2.1 p q α β
  dsimp only [] at hh
  rw [hj, hj, hj] at hh
  exact hh

theorem rationalToComplexLinear_one (X : TopCat.{0}) :
    rationalToComplexLinear X 0
        ((X.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ 0
          (X.constSingularCocycle ℚ (𝟙 (ModuleCat.of ℚ ℚ)))) =
      (X.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        (X.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))) := by
  have hj : ∀ (W : TopCat.{0}) (n : ℕ) (x : ratCoh W n),
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ W).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) W).1.2 n ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℂ W).1).hom).hom x : cplxCoh W n) =
        rationalToComplexLinear W n x :=
    fun W n x => (rationalToComplexCohomology_apply W n x).symm.trans
      (rationalToComplexLinear_apply W n x).symm
  have hh := (rationalToComplex_pullback_cup_unit (𝟙 X)).2.2
  dsimp only [] at hh
  rw [hj] at hh
  exact hh

theorem finiteDimensional_uliftChainHomology (Y : Type) [TopologicalSpace Y]
    (hfin : ∀ n : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of Y) n : Type)) (n : ℕ) :
    FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Y)).homology n) := by
  haveI := hfin n
  have hdual : Module.Finite ℚ
      (Module.Dual ℚ (AlgebraicTopology.Singular.Homology ℚ (TopCat.of Y) n : Type)) :=
    Module.Finite.equiv
      (AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ (TopCat.of Y) n)
  have hhom : Module.Finite ℚ
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of Y) |>.homology n : Type) :=
    (Module.finite_dual_iff ℚ).mp hdual
  haveI := hhom
  exact Module.Finite.equiv
    (CategoryTheory.Iso.toLinearEquiv
      (HomologicalComplex.homologyMapIso
        (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).mapIso
          (ULift.moduleEquiv (R := ℚ) (M := ℚ)).toModuleIso.symm).app (TopCat.of Y)) n))

/-- Extension of scalars from rational to complex singular cohomology is an
equivalence in each degree, under degreewise finite-dimensional rational
cohomology. -/
theorem rationalTensorComplexEquiv_exists (Y : Type) [TopologicalSpace Y]
    (hfin : ∀ n : ℕ, Module.Finite ℚ
      (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of Y) n : Type)) (d : ℕ) :
    ∃ E : ℂ ⊗[ℚ] ratCoh (TopCat.of Y) d ≃ₗ[ℂ] stageCoh (TopCat.of Y) d,
      ∀ a : ratCoh (TopCat.of Y) d,
        E ((1 : ℂ) ⊗ₜ[ℚ] a) = rationalToComplexCohomology (TopCat.of Y) d a := by
  have hfinUL : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of Y)).homology n) :=
    fun n => finiteDimensional_uliftChainHomology Y hfin n
  obtain ⟨⟨eUL, heUL⟩, -, -⟩ :=
    finiteComparison_rationalToComplexCoefficients Y hfinUL d
  dsimp only [] at heUL
  let isoQ : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) d).obj (Opposite.op (TopCat.of Y)) ≃ₗ[ℚ]
      ratCoh (TopCat.of Y) d :=
    CategoryTheory.Iso.toLinearEquiv
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) d).mapIso
        (singularCochainULiftIso ℚ (TopCat.of Y)).1)
  let isoC : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) d).obj (Opposite.op (TopCat.of Y)) ≃ₗ[ℂ]
      stageCoh (TopCat.of Y) d :=
    CategoryTheory.Iso.toLinearEquiv
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) d).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y)).1)
  have hjc : ∀ x : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) d).obj (Opposite.op (TopCat.of Y)),
      ((rationalToComplexBettiCoefficients (TopCat.of Y)).1.2.1 d).hom x =
        ((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of Y)).1.2 d).hom x := by
    intro x
    rw [(rationalToComplexBettiCoefficients (TopCat.of Y)).2.2.1 d]
    rfl
  have h1 : ∀ (c : ℂ) (x : (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) d).obj (Opposite.op (TopCat.of Y))),
      eUL (c ⊗ₜ[ℚ] x) =
        c • ((rationalToComplexBettiCoefficients (TopCat.of Y)).1.2.1 d).hom x := by
    intro c x
    exact (congrFun (congrArg DFunLike.coe heUL) (c ⊗ₜ[ℚ] x)).trans
      (LinearMap.liftBaseChange_tmul ℂ
        ((rationalToComplexBettiCoefficients (TopCat.of Y)).1.2.1 d).hom c x)
  refine ⟨(isoQ.symm.baseChange ℚ ℂ).trans (eUL.trans isoC), fun a => ?_⟩
  rw [← rationalToComplexLinear_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, h1, hjc]
  exact (congrArg isoC (one_smul ℂ
    (((singularCoefficientChange (algebraMap ℚ ℂ) (TopCat.of Y)).1.2 d).hom
      (isoQ.symm a)))).trans
    ((rationalToComplexCohomology_apply (TopCat.of Y) d a).symm.trans
      (rationalToComplexLinear_apply (TopCat.of Y) d a).symm)

end HodgeAtoms
