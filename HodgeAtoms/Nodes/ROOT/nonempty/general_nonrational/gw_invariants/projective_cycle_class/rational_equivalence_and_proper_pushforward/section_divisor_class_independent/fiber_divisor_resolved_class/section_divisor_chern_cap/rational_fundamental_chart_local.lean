module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClass
public import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.ComplexClass

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

open AlgebraicGeometry.ComplexPoint

/-- The local image of the rational fundamental class at a point of a holomorphic chart is
the standard complex local class transported along the chart. -/
@[blueprint "rational_fundamental_chart_local"]
theorem rationalFundamentalClass_chartLocal
    (N : ℕ) (Y : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension N Y.hom] [IsProjective Y.hom]
    (φ : OpenPartialHomeomorph (ComplexPoint Y) (Fin N → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin N → ℂ) ω (ComplexPoint Y))
    (y : ComplexPoint Y) (hy : y ∈ φ.source) :
    (relativeHomologyProjection ℚ (pointComplementPair y) (2 * N)).hom
        (rationalFundamentalClass N Y) =
      relativeHomologyMap ℚ (2 * N) (chartModelEmbeddingPair N φ y hy)
        (standardComplexLocalClass ℚ N) := by
  -- The coefficient-change maps and the contract clauses we need.
  set ρ : ℤ →+* ℚ := Int.castRingHom ℚ with hρ
  set coeffH : ∀ (X : TopCat.{0}) (j : ℕ), Homology ℤ X j →+ Homology ℚ X j :=
    fun X j => (generalChainCoefficientChange.1 ρ).2.2.2.1 X j with hcoeffH
  set coeffR : ∀ (P : TopPair.{0}) (j : ℕ), RelativeHomology ℤ P j →+ RelativeHomology ℚ P j :=
    fun P j => (generalChainCoefficientChange.1 ρ).2.2.2.2 P j with hcoeffR
  have hcontra := generalChainCoefficientChange.2.1 ρ
  -- Clause 15 (projection compatibility), clause 14 (relative naturality).
  have hproj : ∀ (P : TopPair.{0}) (j : ℕ) (c : Homology ℤ P.fst j),
      coeffR P j ((relativeHomologyProjection ℤ P j).hom c) =
        (relativeHomologyProjection ℚ P j).hom (coeffH P.fst j c) :=
    hcontra.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnat : ∀ (P Q : TopPair.{0}) (f : P ⟶ Q) (j : ℕ) (c : RelativeHomology ℤ P j),
      coeffR Q j (relativeHomologyMap ℤ j f c) =
        relativeHomologyMap ℚ j f (coeffR P j c) :=
    hcontra.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- The integral class and its local characterization.
  set cZ : Homology ℤ (TopCat.of (ComplexPoint Y)) (2 * N) :=
    Classical.choose (integral_complex_fundamental_class N Y).exists with hcZ
  have hcZspec : (relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom cZ =
      chartLocalClass N φ y hy :=
    Classical.choose_spec (integral_complex_fundamental_class N Y).exists y φ hφ hy
  -- Coefficient change sends the integral standard real class to the rational one.
  have hstdLocal : ∀ d : ℕ, coeffR (puncturedPair ℝ d) d (standardLocalClass ℤ d) =
      standardLocalClass ℚ d := by
    intro d
    set P := puncturedPair ℝ d with hP
    have hform := hcontra.2.2.2.2.2.2.2.2.2.2.2.1 P d
    have hproj7 := hcontra.2.2.2.2.2.2.1 P
    have hsimple4 := hcontra.2.2.2.1
    have hcanon := hcontra.2.2.2.2.2.2.2.2.2.1
    -- The cyclesMap sends the integral standard cycle to the rational one.
    have hcyc : (HomologicalComplex.cyclesMap
        ((generalChainCoefficientChange.1 ρ).2.2.1 P) d).hom
        ((standardLocalCycle ℤ d).hom 1) =
        ((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
          (ModuleCat.restrictScalars ρ)).inv.hom
          ((standardLocalCycle ℚ d).hom 1) := by
      have hinj : Function.Injective
          ((HomologicalComplex.iCycles
            (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)) d).hom) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hinj
      have h7f : (relativeChainProjection ℤ P).f d ≫
            ((generalChainCoefficientChange.1 ρ).2.2.1 P).f d =
          ((generalChainCoefficientChange.1 ρ).2.1 P.fst).f d ≫
            (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).map (relativeChainProjection ℚ P)).f d := by
        have h := congrArg (fun φ : ((chainPairFunctor ℤ).obj P).right ⟶
            (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)) => φ.f d)
          hproj7
        simp only [HomologicalComplex.comp_f] at h
        exact h
      have h4 : (((generalChainCoefficientChange.1 ρ).2.1 P.fst).f d).hom
            ((standardAmbientSimplexChain ℤ d).hom 1) =
          (standardAmbientSimplexChain ℚ d).hom 1 := by
        have h := hsimple4 P.fst d (standardSingularSimplex d) 1
        simp only [standardAmbientSimplexChain, map_one] at h ⊢
        exact h
      have hinvcycle : ((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).hom
          (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).inv.hom
            ((standardLocalCycle ℚ d).hom 1)) = (standardLocalCycle ℚ d).hom 1 :=
        ConcreteCategory.congr_hom
          (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).inv_hom_id)
          ((standardLocalCycle ℚ d).hom 1)
      have hmc := congrArg (fun φ :
            (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)).cycles d ⟶
            (ModuleCat.restrictScalars ρ).obj
              (((relativeChainFunctor ℚ).obj P).X d) => φ.hom
          (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).inv.hom
            ((standardLocalCycle ℚ d).hom 1)))
        (CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles
          (S := ((relativeChainFunctor ℚ).obj P).sc d)
          (F := ModuleCat.restrictScalars ρ))
      simp only [ModuleCat.comp_apply] at hmc
      calc ((HomologicalComplex.iCycles
              (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)) d).hom)
            ((HomologicalComplex.cyclesMap
              ((generalChainCoefficientChange.1 ρ).2.2.1 P) d).hom
              ((standardLocalCycle ℤ d).hom 1))
          = (((generalChainCoefficientChange.1 ρ).2.2.1 P).f d).hom
              (((HomologicalComplex.iCycles ((relativeChainFunctor ℤ).obj P) d).hom)
                ((standardLocalCycle ℤ d).hom 1)) := by
            rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i,
              ModuleCat.comp_apply]
        _ = (((generalChainCoefficientChange.1 ρ).2.2.1 P).f d).hom
              ((standardLocalChain ℤ d).hom 1) := by
            congr 1
            have h := HomologicalComplex.liftCycles_i ((relativeChainFunctor ℤ).obj P)
              (standardLocalChain ℤ d) ((ComplexShape.down ℕ).next d) rfl
              (standardLocalChain_boundary ℤ d)
            exact congrArg (fun φ : ModuleCat.of ℤ ℤ ⟶
              ((relativeChainFunctor ℤ).obj P).X d => φ.hom 1) h
        _ = ((standardAmbientSimplexChain ℤ d ≫
              (relativeChainProjection ℤ P).f d ≫
              ((generalChainCoefficientChange.1 ρ).2.2.1 P).f d).hom) 1 := by
            have e : ((standardAmbientSimplexChain ℤ d ≫
                (relativeChainProjection ℤ P).f d ≫
                ((generalChainCoefficientChange.1 ρ).2.2.1 P).f d).hom) 1 =
              (((generalChainCoefficientChange.1 ρ).2.2.1 P).f d).hom
                (((standardAmbientSimplexChain ℤ d ≫
                  (relativeChainProjection ℤ P).f d).hom) 1) :=
              (ModuleCat.comp_apply _ _ _).trans (ModuleCat.comp_apply _ _ _)
            exact e.symm
        _ = ((standardAmbientSimplexChain ℤ d ≫
              ((generalChainCoefficientChange.1 ρ).2.1 P.fst).f d ≫
              (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
                (ComplexShape.down ℕ)).map (relativeChainProjection ℚ P)).f d).hom) 1 :=
            congrArg (fun φ : ((chainPairFunctor ℤ).obj P).right.X d ⟶
              (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)).X d =>
              ((standardAmbientSimplexChain ℤ d) ≫ φ).hom 1) h7f
        _ = ((HomologicalComplex.iCycles
              (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)) d).hom)
              (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
                (ModuleCat.restrictScalars ρ)).inv.hom
                ((standardLocalCycle ℚ d).hom 1)) := by
            have e1 : ((standardAmbientSimplexChain ℤ d ≫
                ((generalChainCoefficientChange.1 ρ).2.1 P.fst).f d ≫
                (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
                  (ComplexShape.down ℕ)).map (relativeChainProjection ℚ P)).f d).hom) 1 =
              ((((ModuleCat.restrictScalars ρ).mapHomologicalComplex
                (ComplexShape.down ℕ)).map (relativeChainProjection ℚ P)).f d).hom
                ((standardAmbientSimplexChain ℚ d).hom 1) :=
              (ModuleCat.comp_apply _ _ _).trans
                (congrArg _ ((ModuleCat.comp_apply _ _ _).trans h4))
            have h := HomologicalComplex.liftCycles_i ((relativeChainFunctor ℚ).obj P)
              (standardLocalChain ℚ d) ((ComplexShape.down ℕ).next d) rfl
              (standardLocalChain_boundary ℚ d)
            have h2 := congrArg (fun φ : ModuleCat.of ℚ ℚ ⟶
              ((relativeChainFunctor ℚ).obj P).X d => φ.hom 1) h
            exact e1.trans (h2.symm.trans ((congrArg _ hinvcycle).symm.trans hmc))
    -- The comparison iso sends the restricted class to the rational class.
    have hiso : ((((ModuleCat.restrictScalars ρ).mapHomologicalComplexCompHomologyFunctorIso
          (ComplexShape.down ℕ) d).symm).inv.app
        ((relativeChainFunctor ℚ).obj P)).hom
        ((((ModuleCat.restrictScalars ρ).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)).homologyπ d
          ((HomologicalComplex.cyclesMap
            ((generalChainCoefficientChange.1 ρ).2.2.1 P) d).hom
            ((standardLocalCycle ℤ d).hom 1))) =
        (((relativeChainFunctor ℚ).obj P).homologyπ d)
          ((standardLocalCycle ℚ d).hom 1) := by
      rw [hcyc]
      have hinvapp : (((ModuleCat.restrictScalars ρ).mapHomologicalComplexCompHomologyFunctorIso
            (ComplexShape.down ℕ) d).symm).inv.app ((relativeChainFunctor ℚ).obj P) =
          ((((relativeChainFunctor ℚ).obj P).sc d).mapHomologyIso
            (ModuleCat.restrictScalars ρ)).hom := by
        have h10 := hcanon ((relativeChainFunctor ℚ).obj P) d
        apply (cancel_mono (((((relativeChainFunctor ℚ).obj P).sc d).mapHomologyIso
          (ModuleCat.restrictScalars ρ)).inv)).1
        change _ ≫ ((((relativeChainFunctor ℚ).obj P).sc d).mapHomologyIso
            (ModuleCat.restrictScalars ρ)).symm.hom = _
        rw [← h10]
        exact (congrArg (fun F => F.app ((relativeChainFunctor ℚ).obj P))
          (((ModuleCat.restrictScalars ρ).mapHomologicalComplexCompHomologyFunctorIso
            (ComplexShape.down ℕ) d).symm.inv_hom_id)).trans (Iso.hom_inv_id _).symm
      rw [hinvapp]
      have hmp := Stacks.Homology.mapHomologyIso_homologyπ
        (((relativeChainFunctor ℚ).obj P).sc d) (ModuleCat.restrictScalars ρ)
      have hinvcycle : ((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).hom
          (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).inv.hom
            ((standardLocalCycle ℚ d).hom 1)) = (standardLocalCycle ℚ d).hom 1 :=
        ConcreteCategory.congr_hom
          (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).inv_hom_id)
          ((standardLocalCycle ℚ d).hom 1)
      have helem := congrArg (fun φ :
            (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj ((relativeChainFunctor ℚ).obj P)).cycles d ⟶
            (ModuleCat.restrictScalars ρ).obj
              (((relativeChainFunctor ℚ).obj P).homology d) => φ.hom
          (((((relativeChainFunctor ℚ).obj P).sc d).mapCyclesIso
            (ModuleCat.restrictScalars ρ)).inv.hom
            ((standardLocalCycle ℚ d).hom 1))) hmp
      simp only [ModuleCat.comp_apply] at helem
      exact helem.trans (congrArg
        (((ModuleCat.restrictScalars ρ).map
          (((relativeChainFunctor ℚ).obj P).homologyπ d)).hom) hinvcycle)
    -- Assemble via the form clause.
    have step1 : coeffR P d (standardLocalClass ℤ d) =
        ((HomologicalComplex.homologyMap
            ((generalChainCoefficientChange.1 ρ).2.2.1 P) d ≫
          (((ModuleCat.restrictScalars ρ).mapHomologicalComplexCompHomologyFunctorIso
            (ComplexShape.down ℕ) d).symm).inv.app
            ((relativeChainFunctor ℚ).obj P)).hom)
          (standardLocalClass ℤ d) := by
      have h := congrArg (fun F : RelativeHomology ℤ P d →+ RelativeHomology ℚ P d =>
        F (standardLocalClass ℤ d)) hform
      simp only [hcoeffR] at h ⊢
      rw [h]
      try rfl
    exact step1.trans ((ModuleCat.comp_apply _ _ _).trans
      ((congrArg _ (HomologicalComplex.moduleCat_homologyMap_homologyπ _ d _)).trans hiso))

  -- Coefficient change sends the integral standard complex class to the rational one.
  have htransport : ∀ {j₁ j₂ : ℕ} (h : j₁ = j₂)
      (x : RelativeHomology ℤ (puncturedPair ℂ N) j₁),
      coeffR (puncturedPair ℂ N) j₂ (h ▸ x) = h ▸ coeffR (puncturedPair ℂ N) j₁ x := by
    intro j₁ j₂ h x
    subst h
    rfl
  have hstd : coeffR (puncturedPair ℂ N) (2 * N) (standardComplexLocalClass ℤ N) =
      standardComplexLocalClass ℚ N := by
    have h1 : coeffR (puncturedPair ℂ N) (N * 2)
        ((standardComplexRealRelativeHomologyIso ℤ N).inv.hom
          (standardLocalClass ℤ (N * 2))) =
        (standardComplexRealRelativeHomologyIso ℚ N).inv.hom
          (standardLocalClass ℚ (N * 2)) := by
      have hinv : ∀ (R : Type) [CommRing R],
          (standardComplexRealRelativeHomologyIso R N).inv.hom =
            relativeHomologyMap R (N * 2) (standardComplexRealPairIso N).inv := fun R _ =>
        rfl
      rw [hinv ℤ, hinv ℚ, hnat _ _ _ _ _, hstdLocal]
    calc coeffR (puncturedPair ℂ N) (2 * N) (standardComplexLocalClass ℤ N)
        = (Nat.mul_comm N 2) ▸ coeffR (puncturedPair ℂ N) (N * 2)
            ((standardComplexRealRelativeHomologyIso ℤ N).inv.hom
              (standardLocalClass ℤ (N * 2))) :=
          htransport (Nat.mul_comm N 2) _
      _ = (Nat.mul_comm N 2) ▸ (standardComplexRealRelativeHomologyIso ℚ N).inv.hom
            (standardLocalClass ℚ (N * 2)) := by rw [h1]
      _ = standardComplexLocalClass ℚ N := rfl
  have hunfold : rationalFundamentalClass N Y =
      (generalChainCoefficientChange.1 ρ).2.2.2.1 (TopCat.of (ComplexPoint Y)) (2 * N) cZ := rfl
  calc (relativeHomologyProjection ℚ (pointComplementPair y) (2 * N)).hom
        (rationalFundamentalClass N Y)
      = (relativeHomologyProjection ℚ (pointComplementPair y) (2 * N)).hom
          (coeffH (TopCat.of (ComplexPoint Y)) (2 * N) cZ) := by rw [hunfold]
    _ = coeffR (pointComplementPair y) (2 * N)
          ((relativeHomologyProjection ℤ (pointComplementPair y) (2 * N)).hom cZ) :=
        (hproj (pointComplementPair y) (2 * N) cZ).symm
    _ = coeffR (pointComplementPair y) (2 * N) (chartLocalClass N φ y hy) := by
        rw [hcZspec]
    _ = coeffR (pointComplementPair y) (2 * N)
          (relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N φ y hy)
            (standardComplexLocalClass ℤ N)) := by
        rw [chartLocalClass_eq_chartModelEmbedding]
    _ = relativeHomologyMap ℚ (2 * N) (chartModelEmbeddingPair N φ y hy)
          (coeffR (puncturedPair ℂ N) (2 * N) (standardComplexLocalClass ℤ N)) :=
        hnat _ _ _ _ _
    _ = relativeHomologyMap ℚ (2 * N) (chartModelEmbeddingPair N φ y hy)
          (standardComplexLocalClass ℚ N) := by rw [hstd]

end HodgeAtoms
