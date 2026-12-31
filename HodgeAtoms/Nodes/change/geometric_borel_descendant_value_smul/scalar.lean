module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
public import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api
public import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b».api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_scalar.api
import HodgeAtoms.Blueprint.Attr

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

/-- Geometric values of descendant integrals are homogeneous under scalar multiplication of an
insertion slot and the value polynomial. -/
theorem geometricBorelDescendantValue_smul_scalar
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (v : Fin n → H)
      (a : Fin n → ℕ) (i : Fin n) (c : ℂ) (p : Polynomial ℂ),
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y n d (Function.update v i (Polynomial.C c • v i)) a
        (Polynomial.C c * p) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro n d v a i c p hp
  let v' : Fin n → H := Function.update v i (Polynomial.C c • v i)
  have hC_smul : Polynomial.C c • v i = c • v i := by
    change (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)
      (Polynomial.C c)) * v i = c • v i
    rw [Polynomial.aeval_C]
    exact (Algebra.smul_def c (v i)).symm
  have hval_C : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.C c * p) =
      c • Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) p := by
    rw [map_mul, Polynomial.aeval_C]
    exact (Algebra.smul_def c (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) p)).symm
  let valueAt : (ins : Fin n → H) → (∀ s, FiniteBorelDescendantStage
      (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s)
      (borelApproximation PUnit s)) → (s q : ℕ) →
      ↥(Cohomology ℂ (borelApproximation PUnit s) q) :=
    fun ins stages s q =>
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => atStage[ComplexPoint Y.over, s] (ins j)) a) q
  have hcoeff_smul : ∀ (stages : ∀ s, FiniteBorelDescendantStage
      (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s)
      (borelApproximation PUnit s)) (s q : ℕ),
      valueAt v' stages s q = c • valueAt v stages s q := by
    intro stages s q
    have hgamma : (fun j => atStage[ComplexPoint Y.over, s] (v' j)) =
        Function.update (fun j => atStage[ComplexPoint Y.over, s] (v j)) i
          (c • atStage[ComplexPoint Y.over, s] (v i)) := by
      funext j
      by_cases h : j = i
      · rw [h]
        simp only [v', Function.update_self, hC_smul]
        change atStage[ComplexPoint Y.over, s] (c • v i) =
          c • atStage[ComplexPoint Y.over, s] (v i)
        exact (atStage[ComplexPoint Y.over, s]).map_smul c (v i)
      · simp only [v', Function.update_of_ne h]
    have hself : Function.update (fun j => atStage[ComplexPoint Y.over, s] (v j)) i
        (atStage[ComplexPoint Y.over, s] (v i)) =
        (fun j => atStage[ComplexPoint Y.over, s] (v j)) := Function.update_eq_self i _
    have h := finiteBorelDescendantCoefficient_slot_smul_scalar d
      (representedStableMapNumericalFiber Y d) Prod.fst
      (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
      (mem_representedStableMapNumericalFiber Y d) (stages s)
      (fun j => atStage[ComplexPoint Y.over, s] (v j)) i c
      (atStage[ComplexPoint Y.over, s] (v i)) a
    rw [hself] at h
    have h' := congrArg (fun z => z q) h
    change (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => atStage[ComplexPoint Y.over, s] (v' j)) a) q =
      c • (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => atStage[ComplexPoint Y.over, s] (v j)) a) q
    rw [hgamma]
    exact h'
  have hintegral_eq : ∀ (ins : Fin n → H)
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s
          ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages ins a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a))),
      geometricBorelDescendantIntegral Y n d ins a stages mark compat =
        ∑ r ∈ Finset.range (stableMapBorelDescendantDegreeBound Y n d
            (fun i => (ins i).support) a + 1),
          DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) r
            ((HomologicalComplex.homologyMap
              ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom
              ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
                (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
                (mem_representedStableMapNumericalFiber Y d) (stages r)
                (fun i => atStage[ComplexPoint Y.over, r] (ins i)) a) r)) := by
    intro ins stages mark compat
    have h1 : geometricBorelDescendantIntegral Y n d ins a stages mark compat =
        representedBorelDescendantAssembly Y n d stages ins a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)
          (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 compat :=
      geometricBorelDescendantIntegral_eq Y n d ins a stages mark compat
    rw [h1]
    have h2 : representedBorelDescendantAssembly Y n d stages ins a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)
          (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 compat =
        tequivariantGromovWittenDescendantTheory d (representedStableMapNumericalFiber Y d)
          Prod.fst (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
          (mem_representedStableMapNumericalFiber Y d) (ComplexPoint Y.over) stages ins a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)
          (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 compat :=
      representedBorelDescendantAssembly_eq Y n d stages ins a _ _ compat
    rw [h2]
    exact tequivariantGromovWittenDescendantTheory_apply d (representedStableMapNumericalFiber Y d)
      Prod.fst (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
      (mem_representedStableMapNumericalFiber Y d) (ComplexPoint Y.over) stages ins a
      (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)
      (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 compat
  have hcomponent : ∀ (ins : Fin n → H)
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s
          ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages ins a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a))) (r : ℕ),
      (geometricBorelDescendantIntegral Y n d ins a stages mark compat) r =
        (HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom
          ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
            (mem_representedStableMapNumericalFiber Y d) (stages r)
            (fun i => atStage[ComplexPoint Y.over, r] (ins i)) a) r) := by
    intro ins stages mark compat r
    change DirectSum.component ℂ ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) r
      (geometricBorelDescendantIntegral Y n d ins a stages mark compat) = _
    rw [hintegral_eq ins stages mark compat]
    let Hq := fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)
    have hcomponent_of (j : ℕ) (x : Hq j) :
        DirectSum.component ℂ ℕ Hq r (DirectSum.of Hq j x) =
          if h : j = r then Eq.recOn h x else 0 :=
      DirectSum.component.of ℂ r j x
    rw [map_sum]
    by_cases hrb : r ≤ stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a
    · rw [Finset.sum_eq_single r]
      · have hx (x : Hq r) :
            DirectSum.component ℂ ℕ Hq r (DirectSum.of Hq r x) = x :=
          (hcomponent_of r x).trans (dite_eq_left rfl)
        exact hx _
      · intro j _ hj
        exact (hcomponent_of j _).trans (dite_eq_right hj)
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero]
      · have hz : (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d)
            Prod.fst (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
            (mem_representedStableMapNumericalFiber Y d)
            (stages r) (fun i => atStage[ComplexPoint Y.over, r] (ins i)) a) r = 0 :=
          (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 r r (by omega) (by omega)
        rw [hz, map_zero]
        rfl
      · intro j hj
        have hjr : j ≠ r := by
          have := Finset.mem_range.mp hj
          omega
        exact (hcomponent_of j _).trans (dite_eq_right hjr)
  let compatProp (ins : Fin n → H)
      (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s)) : Prop :=
    ∀ s t q (hst : s ≤ t), q ≤ 2 * s →
      cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (valueAt ins stages t q) =
        valueAt ins stages s q
  have hint_smul : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s
          ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (cv : compatProp v stages) (cv' : compatProp v' stages),
      geometricBorelDescendantIntegral Y n d v' a stages mark cv' =
        c • geometricBorelDescendantIntegral Y n d v a stages mark cv := by
    intro stages mark cv cv'
    apply DirectSum.ext
    intro r
    change (geometricBorelDescendantIntegral Y n d v' a stages mark cv') r =
      (c • geometricBorelDescendantIntegral Y n d v a stages mark cv) r
    rw [DirectSum.smul_apply, hcomponent v' stages mark cv' r, hcomponent v stages mark cv r]
    change ((HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom)
        (valueAt v' stages r r) =
      c • ((HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom)
        (valueAt v stages r r)
    rw [hcoeff_smul stages r r]
    exact map_smul _ c _
  by_cases hc0 : c = 0
  · subst hc0
    have hcoeff_zero : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s)) (s q : ℕ),
        valueAt v' stages s q = 0 := by
      intro stages s q
      rw [hcoeff_smul stages s q]
      simp
    have hint_zero : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s))
        (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
          IsGeometricStableMapBorelStage Y n x.val.2 s
            ((stages s).reindex (fun _ : PUnit.{1} => x)))
        (cv' : compatProp v' stages),
        geometricBorelDescendantIntegral Y n d v' a stages mark cv' = 0 := by
      intro stages mark cv'
      apply DirectSum.ext
      intro r
      change (geometricBorelDescendantIntegral Y n d v' a stages mark cv') r = 0
      rw [hcomponent v' stages mark cv' r]
      change ((HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom)
          (valueAt v' stages r r) = 0
      rw [hcoeff_zero stages r r, map_zero]
    have hzero_val : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
        (Polynomial.C (0 : ℂ) * p) = 0 := by
      rw [hval_C]
      simp
    constructor
    · obtain ⟨stages, mark, cv, hval⟩ := hp.1
      let cv' : compatProp v' stages := by
        intro s t q hst hq
        rw [hcoeff_zero stages t q, hcoeff_zero stages s q]
        simp
      refine ⟨stages, mark, cv', ?_⟩
      rw [hzero_val, hint_zero stages mark cv']
    · intro stages mark cv'
      rw [hzero_val, hint_zero stages mark cv']
  · have hcancel : ∀ (s q : ℕ)
        {x y : ↥(Cohomology ℂ (borelApproximation PUnit s) q)},
        c • x = c • y → x = y := by
      intro s q x y hxy
      have h := congrArg (fun z => c⁻¹ • z) hxy
      simpa [smul_smul, inv_mul_cancel₀ hc0] using h
    have hmap_smul : ∀ (s t q : ℕ) (hst : s ≤ t)
        (x : ↥(Cohomology ℂ (borelApproximation PUnit t) q)),
        cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (c • x) =
          c • cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) x := by
      intro s t q hst x
      exact map_smul (cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst)) c x
    have hcompat_of_new : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s))
        (cv' : compatProp v' stages), compatProp v stages := by
      intro stages cv' s t q hst hq
      have hnew := cv' s t q hst hq
      rw [hcoeff_smul stages t q, hcoeff_smul stages s q, hmap_smul] at hnew
      exact hcancel s q hnew
    have hcompat_new : ∀ (stages : ∀ s, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s)
        (borelApproximation PUnit s))
        (cv : compatProp v stages), compatProp v' stages := by
      intro stages cv s t q hst hq
      have hlin := hmap_smul s t q hst (valueAt v stages t q)
      rw [hcoeff_smul stages t q, hcoeff_smul stages s q, hlin]
      exact congrArg (fun z => c • z) (cv s t q hst hq)
    constructor
    · obtain ⟨stages, mark, cv, hval⟩ := hp.1
      let cv' : compatProp v' stages := hcompat_new stages cv
      refine ⟨stages, mark, cv', ?_⟩
      rw [hval_C, hval, hint_smul stages mark cv cv']
    · intro stages mark cv'
      let cv : compatProp v stages := hcompat_of_new stages cv'
      rw [hval_C, hp.2 stages mark cv, hint_smul stages mark cv cv']

end HodgeAtoms

