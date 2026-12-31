module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api

/-!
# The value of a descendant integral depends only on the stage coefficients
-/

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

attribute [local instance] Classical.propDecidable

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option quotPrecheck false

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

local notation "atStage[" Z "," s "]" =>
  (DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation Z s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Z s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Z s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Z j s hj).op).hom
              (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap))

/-- Two initial sums of a sequence agree if the sequence vanishes beyond both bounds. -/
theorem sum_range_succ_eq_of_vanishing {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b b' : ℕ)
    (h : ∀ q, b < q → f q = 0) (h' : ∀ q, b' < q → f q = 0) :
    ∑ q ∈ Finset.range (b + 1), f q = ∑ q ∈ Finset.range (b' + 1), f q := by
  have key (c c' : ℕ) (hcc : c ≤ c') (hc : ∀ q, c < q → f q = 0) :
      ∑ q ∈ Finset.range (c + 1), f q = ∑ q ∈ Finset.range (c' + 1), f q := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun q _ hq => hc q ?_
    simpa using hq
  exact (key b (max b b') (le_max_left _ _) h).trans (key b' (max b b') (le_max_right _ _) h').symm

/-- If two lists of insertions have the same descendant coefficients on every geometric stage,
then a polynomial with the geometric value of one has the geometric value of the other. -/
theorem IsGeometricBorelDescendantValue.congr_insertions
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v v' : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
    (p : Polynomial ℂ)
    (hcoef : ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
          n s (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
        (_ : ∀ s (c : representedStableMapNumericalFiber Y d),
          IsGeometricStableMapBorelStage Y n c.val.2 s
            ((stages s).reindex (fun _ : PUnit.{1} => c))) (s : ℕ),
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun i => atStage[ComplexPoint Y.over, s] (v i)) a =
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun i => atStage[ComplexPoint Y.over, s] (v' i)) a)
    (h : IsGeometricBorelDescendantValue Y n d v a p) :
    IsGeometricBorelDescendantValue Y n d v' a p := by
  have key : ∀ stages mark compat compat',
      geometricBorelDescendantIntegral Y n d v a stages mark compat =
        geometricBorelDescendantIntegral Y n d v' a stages mark compat' := by
    intro stages mark compat compat'
    have hb := (stableMapBorelDescendantDegreeSupport Y n d v a stages mark).1
    have hb' := (stableMapBorelDescendantDegreeSupport Y n d v' a stages mark).1
    rw [geometricBorelDescendantIntegral_eq, geometricBorelDescendantIntegral_eq,
      representedBorelDescendantAssembly_eq, representedBorelDescendantAssembly_eq]
    have hc := hcoef stages mark
    refine Eq.trans ?_ (sum_range_succ_eq_of_vanishing (fun q =>
      DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
      ((HomologicalComplex.homologyMap ((betti_hc_cochain_comparison ℂ).choose
        (borelApproximation PUnit q)).inv q).hom
        (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages q)
          (fun i => atStage[ComplexPoint Y.over, q] (v' i)) a q)))
      (stableMapBorelDescendantDegreeBound Y n d (fun i => (v i).support) a)
      (stableMapBorelDescendantDegreeBound Y n d (fun i => (v' i).support) a) ?_ ?_)
    · refine Finset.sum_congr rfl fun q _ => ?_
      exact congrArg (fun z : DirectSum ℕ (fun j => ↥(Cohomology ℂ (borelApproximation PUnit q) j)) =>
        DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
          ((HomologicalComplex.homologyMap ((betti_hc_cochain_comparison ℂ).choose
            (borelApproximation PUnit q)).inv q).hom (z q))) (hc q)
    · intro q hq
      have h0 := (congrArg (fun z : DirectSum ℕ
        (fun j => ↥(Cohomology ℂ (borelApproximation PUnit q) j)) => z q) (hc q)).symm.trans
        (hb q q (by omega) hq)
      refine (congrArg (fun z => DirectSum.of
        (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
          ((HomologicalComplex.homologyMap ((betti_hc_cochain_comparison ℂ).choose
            (borelApproximation PUnit q)).inv q).hom z)) h0).trans ?_
      rw [map_zero]
      exact map_zero (DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q)
    · intro q hq
      refine (congrArg (fun z => DirectSum.of
        (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
          ((HomologicalComplex.homologyMap ((betti_hc_cochain_comparison ℂ).choose
            (borelApproximation PUnit q)).inv q).hom z)) (hb' q q (by omega) hq)).trans ?_
      rw [map_zero]
      exact map_zero (DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q)
  obtain ⟨⟨stages, mark, compat, hval⟩, hall⟩ := h
  refine ⟨⟨stages, mark, ?_, ?_⟩, fun stages mark compat' => ?_⟩
  · intro s t q hst hq
    have h1 := compat s t q hst hq
    have hs := congrArg (fun z : DirectSum ℕ
        (fun j => ↥(Cohomology ℂ (borelApproximation PUnit s) j)) => z q) (hcoef stages mark s)
    have ht := congrArg (fun z : DirectSum ℕ
        (fun j => ↥(Cohomology ℂ (borelApproximation PUnit t) j)) =>
          cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (z q)) (hcoef stages mark t)
    exact ht.symm.trans (h1.trans hs)
  · exact hval.trans (key stages mark compat _)
  · refine (hall stages mark ?_).trans (key stages mark _ compat')
    intro s t q hst hq
    have h1 := compat' s t q hst hq
    have hs := congrArg (fun z : DirectSum ℕ
        (fun j => ↥(Cohomology ℂ (borelApproximation PUnit s) j)) => z q) (hcoef stages mark s)
    have ht := congrArg (fun z : DirectSum ℕ
        (fun j => ↥(Cohomology ℂ (borelApproximation PUnit t) j)) =>
          cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (z q)) (hcoef stages mark t)
    exact ht.trans (h1.trans hs.symm)

end HodgeAtoms
