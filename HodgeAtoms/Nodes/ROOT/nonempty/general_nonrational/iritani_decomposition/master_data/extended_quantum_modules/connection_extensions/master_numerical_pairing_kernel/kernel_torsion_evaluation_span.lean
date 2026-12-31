module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.pairing_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.equivariantDivisorPairing.api

public section

open CategoryTheory AlgebraicTopology Bundle

namespace HodgeAtoms

/-- Vanishing of the integral Kronecker pairing on the equivariant divisor pairing kernel
for integral classes whose complexification lies in the complex span of the equivariant
first Chern classes of the equivariant line bundles tested by the kernel. -/
@[blueprint "master_numerical_pairing_kernel.kernel_torsion_evaluation_span"]
theorem masterNumericalPairingKernel_kernelTorsionEvaluation_span
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (H : AddSubgroup ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation Y 2) 2))
    (β : H) (hβ : β ∈ equivariantDivisorPairingKernel Y H)
    (a : (borelApproximation Y 2).integralCohomology 2)
    (ha : ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ (borelApproximation Y 2)).1).inv ≫
          (singularCoefficientChange (Int.castRingHom ℂ) (borelApproximation Y 2)).1.2 2 ≫
          (ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)).map
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
              (singularCochainULiftIso ℂ (borelApproximation Y 2)).1)).hom).hom
        ((borelApproximation Y 2).integralCohomologyEquiv 2 a)) ∈
      Submodule.span ℂ
        { c : borelCohomology (ModuleCat.of ℂ ℂ) Y 2 |
          ∃ (L : Y → Type)
            (_ : ∀ y, AddCommGroup (L y)) (_ : ∀ y, Module ℂ (L y))
            (_ : ∀ y, TopologicalSpace (L y)) (_ : TopologicalSpace (TotalSpace ℂ L))
            (_ : FiberBundle ℂ L) (_ : VectorBundle ℂ ℂ L)
            (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
            (hρ_one : ∀ (y : Y) (v : L y),
              (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
            (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
              (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
            (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
              (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))),
            c = equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont }) :
    (borelApproximation Y 2).integralKronecker 2 a β.1 = 0 := by
  -- Complex Kronecker evaluation at the complexification of `β.1` vanishes on the span.
  have key : ∀ c ∈ Submodule.span ℂ
        { c : borelCohomology (ModuleCat.of ℂ ℂ) Y 2 |
          ∃ (L : Y → Type)
            (_ : ∀ y, AddCommGroup (L y)) (_ : ∀ y, Module ℂ (L y))
            (_ : ∀ y, TopologicalSpace (L y)) (_ : TopologicalSpace (TotalSpace ℂ L))
            (_ : FiberBundle ℂ L) (_ : VectorBundle ℂ ℂ L)
            (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
            (hρ_one : ∀ (y : Y) (v : L y),
              (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
            (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
              (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
            (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
              (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))),
            c = equivariantFirstChernClass Y L ρ hρ_one hρ_mul hρ_cont },
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximation Y 2) ℂ 2 c).hom
          (integralToComplexHomology (borelApproximation Y 2) 2 β.1) = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨L, h1, h2, h3, h4, h5, h6, ρ, hρ1, hρ2, hρ3, rfl⟩ := hc
      have hmem : ((@equivariantDivisorPairing Y _ _ _ L h1 h2 h3 h4 h5 h6
            ρ hρ1 hρ2 hρ3).comp H.subtype).ker ∈
          { K : AddSubgroup H |
            ∃ (L : Y → Type)
              (_ : ∀ y, AddCommGroup (L y)) (_ : ∀ y, Module ℂ (L y))
              (_ : ∀ y, TopologicalSpace (L y)) (_ : TopologicalSpace (TotalSpace ℂ L))
              (_ : FiberBundle ℂ L) (_ : VectorBundle ℂ ℂ L)
              (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
              (hρ_one : ∀ (y : Y) (v : L y),
                (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
              (hρ_mul : ∀ (s t : ℂˣ) (y : Y) (v : L y),
                (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
                  ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
              (hρ_cont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
                (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))),
              K = ((equivariantDivisorPairing Y L ρ hρ_one hρ_mul hρ_cont).comp
                H.subtype).ker } :=
        ⟨L, h1, h2, h3, h4, h5, h6, ρ, hρ1, hρ2, hρ3, rfl⟩
      have hβker := sInf_le hmem hβ
      have hpair : @equivariantDivisorPairing Y _ _ _ L h1 h2 h3 h4 h5 h6
          ρ hρ1 hρ2 hρ3 β.1 = 0 := by
        have h0 := AddMonoidHom.mem_ker.mp hβker
        simpa using h0
      exact (@equivariantDivisorPairing_apply Y _ _ _ L h1 h2 h3 h4 h5 h6
        ρ hρ1 hρ2 hρ3 β.1).symm.trans hpair
    | zero =>
      show (ModuleCat.Hom.hom (((borelApproximation Y 2).singularKronecker ℂ 2)
          (0 : (borelApproximation Y 2).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) 2)))
          (integralToComplexHomology (borelApproximation Y 2) 2 β.1) = 0
      simp
    | add x y _ _ ihx ihy =>
      have hadd := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (map_add ((borelApproximation Y 2).singularKronecker ℂ 2) x y))
        (integralToComplexHomology (borelApproximation Y 2) 2 β.1)
      refine hadd.trans ?_
      show (((borelApproximation Y 2).singularKronecker ℂ 2) x).hom
            (integralToComplexHomology (borelApproximation Y 2) 2 β.1) +
          (((borelApproximation Y 2).singularKronecker ℂ 2) y).hom
            (integralToComplexHomology (borelApproximation Y 2) 2 β.1) = 0
      rw [ihx, ihy, add_zero]
    | smul r x _ ih =>
      have hsmul := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (map_smul ((borelApproximation Y 2).singularKronecker ℂ 2) r x))
        (integralToComplexHomology (borelApproximation Y 2) 2 β.1)
      refine hsmul.trans ?_
      show r • (((borelApproximation Y 2).singularKronecker ℂ 2) x).hom
            (integralToComplexHomology (borelApproximation Y 2) 2 β.1) = 0
      rw [ih, smul_zero]
  have heval := key _ ha
  rw [integralToComplexHomology_eq] at heval
  have hcompat := (pairingCompat_kronecker_intCast_complex
    (borelApproximation Y 2) 2 ((borelApproximation Y 2).integralCohomologyEquiv 2 a) β.1).trans heval
  have hlin : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) =
      ModuleCat.Algebra.instLinear := Subsingleton.elim _ _
  have hfun_alg := TopCat.singularKronecker_eqToHom
    (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
    Linear.preadditiveIntLinear ModuleCat.Algebra.instLinear hlin
    (borelApproximation Y 2) 2
    ((borelApproximation Y 2).integralCohomologyEquiv 2 a)
  have hfun_alg_eq : eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ)
        (borelApproximation Y 2) 2) hlin) = 𝟙 _ :=
    eqToHom_refl _ _
  rw [hfun_alg_eq] at hfun_alg
  change (@TopCat.singularKronecker _ _ _ _ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
      (borelApproximation Y 2) ℤ _ ModuleCat.Algebra.instLinear 2
      ((borelApproximation Y 2).integralCohomologyEquiv 2 a)) =
    (@TopCat.singularKronecker _ _ _ _ (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ)
      (borelApproximation Y 2) ℤ _ Linear.preadditiveIntLinear 2
      ((borelApproximation Y 2).integralCohomologyEquiv 2 a)) at hfun_alg
  rw [LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfun_alg) β.1] at hcompat
  have hint : ((borelApproximation Y 2).singularKronecker ℤ 2
        ((borelApproximation Y 2).integralCohomologyEquiv 2 a)).hom β.1 = (0 : ℤ) := by
    exact_mod_cast hcompat
  have happ := TopCat.integralKronecker_apply (borelApproximation Y 2) 2 a β.1
  have hfun := TopCat.singularKronecker_instLinear
    (MonoidalCategoryStruct.tensorUnit (ModuleCat.{0} ℤ)) (borelApproximation Y 2) 2
    ((borelApproximation Y 2).integralCohomologyEquiv 2 a)
  have hval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hfun) β.1
  rw [happ]
  exact hval.trans hint

end HodgeAtoms
