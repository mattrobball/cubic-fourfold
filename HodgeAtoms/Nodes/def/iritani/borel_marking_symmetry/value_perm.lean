module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
public import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api
public import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b».api
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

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

/-- A common nonzero scale on all finite-stage coefficients transports a geometric
descendant value, including compatibility for every choice of stages. -/
theorem geometricBorelDescendantValue_of_stage_scale
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (v v' : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (k : Fin n → ℕ) (signC : ℂ) (hsignC : signC ≠ 0) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d v k p)
    (hcoef_stage : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s : ℕ),
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun t => atStage[(ComplexPoint Y.over), s] (v' t)) k =
        signC • finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun t => atStage[(ComplexPoint Y.over), s] (v t)) k)
    : IsGeometricBorelDescendantValue Y n d v' k (Polynomial.C signC * p) := by
  classical
  let Z := ComplexPoint Y.over
  let H := BorelCohomologyRing Z ℂ
  have hval_C : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.C signC * p) =
      signC • Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) p := by
    rw [map_mul, Polynomial.aeval_C]
    exact (Algebra.smul_def signC _).symm
  let valueAt : (ins : Fin n → H) →
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s)) →
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x))) →
      (s q : ℕ) → ↥(Cohomology ℂ (borelApproximation PUnit s) q) :=
    fun ins stages mark s q =>
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun t => atStage[Z, s] (ins t)) k) q
  have hcoeff_perm : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s q : ℕ),
      valueAt v' stages mark s q = signC • valueAt v stages mark s q := by
    intro stages mark s q
    exact congrArg (fun z => z q) (hcoef_stage stages mark s)
  have hintegral_eq : ∀ (ins : Fin n → H)
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages ins k
          (stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k))),
      geometricBorelDescendantIntegral Y n d ins k stages mark compat =
        ∑ r ∈ Finset.range (stableMapBorelDescendantDegreeBound Y n d
            (fun t => (ins t).support) k + 1),
          DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) r
            ((HomologicalComplex.homologyMap
              ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom
              ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
                (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
                (mem_representedStableMapNumericalFiber Y d) (stages r)
                (fun t => atStage[Z, r] (ins t)) k) r)) := by
    intro ins stages mark compat
    have h1 : geometricBorelDescendantIntegral Y n d ins k stages mark compat =
        representedBorelDescendantAssembly Y n d stages ins k
          (stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k)
          (stableMapBorelDescendantDegreeSupport Y n d ins k stages mark).1 compat :=
      geometricBorelDescendantIntegral_eq Y n d ins k stages mark compat
    rw [h1]
    have h2 : representedBorelDescendantAssembly Y n d stages ins k
          (stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k)
          (stableMapBorelDescendantDegreeSupport Y n d ins k stages mark).1 compat =
        tequivariantGromovWittenDescendantTheory d (representedStableMapNumericalFiber Y d)
          Prod.fst (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
          (mem_representedStableMapNumericalFiber Y d) (ComplexPoint Y.over) stages ins k
          (stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k)
          (stableMapBorelDescendantDegreeSupport Y n d ins k stages mark).1 compat :=
      representedBorelDescendantAssembly_eq Y n d stages ins k _ _ compat
    rw [h2]
    exact tequivariantGromovWittenDescendantTheory_apply d (representedStableMapNumericalFiber Y d)
      Prod.fst (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
      (mem_representedStableMapNumericalFiber Y d) (ComplexPoint Y.over) stages ins k
      (stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k)
      (stableMapBorelDescendantDegreeSupport Y n d ins k stages mark).1 compat
  have hcomponent : ∀ (ins : Fin n → H)
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages ins k
          (stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k))) (r : ℕ),
      (geometricBorelDescendantIntegral Y n d ins k stages mark compat) r =
        (HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom
          ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
            (mem_representedStableMapNumericalFiber Y d) (stages r)
            (fun t => atStage[Z, r] (ins t)) k) r) := by
    intro ins stages mark compat r
    change DirectSum.component ℂ ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) r
      (geometricBorelDescendantIntegral Y n d ins k stages mark compat) = _
    rw [hintegral_eq ins stages mark compat]
    let Hq := fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)
    have hcomponent_of (j : ℕ) (x : Hq j) :
        DirectSum.component ℂ ℕ Hq r (DirectSum.of Hq j x) =
          if h : j = r then Eq.recOn h x else 0 :=
      DirectSum.component.of ℂ r j x
    rw [map_sum]
    by_cases hrb : r ≤ stableMapBorelDescendantDegreeBound Y n d (fun t => (ins t).support) k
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
            (stages r) (fun t => atStage[Z, r] (ins t)) k) r = 0 :=
          (stableMapBorelDescendantDegreeSupport Y n d ins k stages mark).1 r r (by omega) (by omega)
        rw [hz, map_zero]
        rfl
      · intro j hj
        have hjr : j ≠ r := by
          have := Finset.mem_range.mp hj
          omega
        exact (hcomponent_of j _).trans (dite_eq_right hjr)
  let compatProp (ins : Fin n → H)
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x))) :
      Prop :=
    ∀ s t q (hst : s ≤ t), q ≤ 2 * s →
      cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (valueAt ins stages mark t q) =
        valueAt ins stages mark s q
  have hint_scale : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (cv : compatProp v stages mark) (cv' : compatProp v' stages mark),
      geometricBorelDescendantIntegral Y n d v' k stages mark cv' =
        signC • geometricBorelDescendantIntegral Y n d v k stages mark cv := by
    intro stages mark cv cv'
    apply DirectSum.ext
    intro r
    change (geometricBorelDescendantIntegral Y n d v' k stages mark cv') r =
      (signC • geometricBorelDescendantIntegral Y n d v k stages mark cv) r
    rw [DirectSum.smul_apply, hcomponent v' stages mark cv' r, hcomponent v stages mark cv r]
    change ((HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom)
        (valueAt v' stages mark r r) =
      signC • ((HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom)
        (valueAt v stages mark r r)
    rw [hcoeff_perm stages mark r r]
    exact map_smul _ signC _
  have hcompat_of_new : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x))),
      compatProp v' stages mark → compatProp v stages mark := by
    intro stages mark cv' s t q hst hq
    have hnew := cv' s t q hst hq
    rw [hcoeff_perm stages mark t q, hcoeff_perm stages mark s q,
      map_smul] at hnew
    have h := congrArg (fun z => signC⁻¹ • z) hnew
    simpa [smul_smul, inv_mul_cancel₀ hsignC] using h
  have hcompat_new : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x))),
      compatProp v stages mark → compatProp v' stages mark := by
    intro stages mark cv s t q hst hq
    rw [hcoeff_perm stages mark t q, hcoeff_perm stages mark s q, map_smul]
    exact congrArg (fun z => signC • z) (cv s t q hst hq)
  show IsGeometricBorelDescendantValue Y n d v' k (Polynomial.C signC * p)
  constructor
  · obtain ⟨stages, mark, cv, hval⟩ := hp.1
    let cv' : compatProp v' stages mark := hcompat_new stages mark cv
    refine ⟨stages, mark, cv', ?_⟩
    rw [hval_C, hval, hint_scale stages mark cv cv']
  · intro stages mark cv'
    let cv : compatProp v stages mark := hcompat_of_new stages mark cv'
    rw [hval_C, hp.2 stages mark cv, hint_scale stages mark cv cv']

open scoped Classical in
/-- A geometric Borel descendant value for homogeneous insertions is transformed by the Koszul
sign of a permutation into a geometric Borel descendant value for the permuted insertions. -/
theorem geometricBorelDescendantValue_perm_homogeneous
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (σ : Equiv.Perm (Fin n))
    (r : Fin n → ℕ)
    (u : ∀ t : Fin n, ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) (r t)))
    (k : Fin n → ℕ) (hk : ∀ t : Fin n, k (σ t) = k t)
    (p : Polynomial ℂ)
    (hstage_perm : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (_mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s : ℕ) (x : representedStableMapNumericalFiber Y d),
      ∃ c : (stages s).P ⟶ (stages s).P,
        complexAnalytification.map c ≫ (stages s).p = (stages s).p ∧
        (∀ t : Fin n, complexAnalytification.map c ≫ (stages s).pr t =
          (stages s).pr (σ t)) ∧
        ∀ (b : Fin n → ℕ) (t : ℕ)
          (hAdeg : (stageCappedCycle (stages s) x b).1 = (t : ℤ))
          (hSdeg : (stageCappedCycle (stages s) x (b ∘ σ)).1 = (t : ℤ)),
          homologyMap ℚ (2 * t) (complexAnalytification.map c)
            (stageEvaluationCycle (stages s) x b t hAdeg) =
          stageEvaluationCycle (stages s) x (b ∘ σ) t hSdeg)
    (hp : IsGeometricBorelDescendantValue Y n d
      (fun t => DirectSum.of (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q))
        (r t) (u t)) k p) :
    IsGeometricBorelDescendantValue Y n d
      (fun t => DirectSum.of (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q))
        (r (σ t)) (u (σ t))) k
      (Polynomial.C ((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) * p) := by
  classical
  let Z := ComplexPoint Y.over
  let H := BorelCohomologyRing Z ℂ
  let v : Fin n → H := fun t => DirectSum.of (borelRingFamily Z) (r t) (u t)
  let v' : Fin n → H := fun t => DirectSum.of (borelRingFamily Z) (r (σ t)) (u (σ t))
  let signInt : ℤ := bulkKoszulSign (fun t => (r t : ℤ)) σ
  let signC : ℂ := (signInt : ℂ)
  have hsignInt_ne : signInt ≠ 0 := by
    dsimp [signInt]
    rw [bulkKoszulSign_pow_eq]
    exact pow_ne_zero _ (by norm_num)
  have hsignC : signC ≠ 0 := by
    dsimp [signC]
    exact_mod_cast hsignInt_ne
  have hcoef_stage : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation Z s) (borelApproximation PUnit s))
      (mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s : ℕ),
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun t => atStage[Z, s] (v' t)) k =
        signC • finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun t => atStage[Z, s] (v t)) k := by
    intro stages mark s
    have hborel_of : ∀ (j : ℕ) (x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) Z j)),
        borelStageRestriction Z s (DirectSum.of (borelRingFamily Z) j x) =
          DirectSum.of (borelStageFamily Z s) j (borelStageComponent Z s j x) := by
      intro j x
      exact borelStageRestriction_of Z s j x
    have hgamma_perm : (fun t => atStage[Z, s] (v' t)) =
        fun t => DirectSum.of (borelStageFamily Z s) (r (σ t))
          (borelStageComponent Z s (r (σ t)) (u (σ t))) := by
      funext t
      dsimp only [v']
      rw [atStage_eq_atStageMap Z s, atStageMap_eq_borelStageRestriction]
      exact hborel_of (r (σ t)) (u (σ t))
    have hgamma_orig : (fun t => atStage[Z, s] (v t)) =
        fun t => DirectSum.of (borelStageFamily Z s) (r t)
          (borelStageComponent Z s (r t) (u t)) := by
      funext t
      dsimp only [v]
      rw [atStage_eq_atStageMap Z s, atStageMap_eq_borelStageRestriction]
      exact hborel_of (r t) (u t)
    let c : ↥(representedStableMapNumericalFiber Y d) → ((stages s).P ⟶ (stages s).P) :=
      fun x => Classical.choose (hstage_perm stages mark s x)
    have hspec : ∀ x : ↥(representedStableMapNumericalFiber Y d),
        complexAnalytification.map (c x) ≫ (stages s).p = (stages s).p ∧
        (∀ t : Fin n, complexAnalytification.map (c x) ≫ (stages s).pr t =
          (stages s).pr (σ t)) ∧
        ∀ (b : Fin n → ℕ) (t : ℕ)
          (hAdeg : (stageCappedCycle (stages s) x b).1 = (t : ℤ))
          (hSdeg : (stageCappedCycle (stages s) x (b ∘ σ)).1 = (t : ℤ)),
          homologyMap ℚ (2 * t) (complexAnalytification.map (c x))
            (stageEvaluationCycle (stages s) x b t hAdeg) =
          stageEvaluationCycle (stages s) x (b ∘ σ) t hSdeg := by
      intro x
      exact Classical.choose_spec (hstage_perm stages mark s x)
    have hk_comp : k ∘ σ = k := funext hk
    have hz : ∀ (x : ↥(representedStableMapNumericalFiber Y d)) (t : ℕ)
        (ht : (stageCappedCycle (stages s) x k).1 = (t : ℤ)),
        homologyMap ℚ (2 * t) (complexAnalytification.map (c x))
          (stageEvaluationCycle (stages s) x k t ht) =
        stageEvaluationCycle (stages s) x k t ht := by
      intro x t ht
      have htS : (stageCappedCycle (stages s) x (k ∘ σ)).1 = (t : ℤ) := by
        rw [hk_comp]
        exact ht
      have hcy := (hspec x).2.2 k t ht htS
      rwa [stageEvaluationCycle_congr_powers (stages s) x hk_comp t htS ht] at hcy
    have hcoef := finiteBorelDescendantCoefficient_perm_of_self_map
      d (representedStableMapNumericalFiber Y d) Prod.fst
      (fun x => x.2 ∈ representedStableMapHomologyClasses Y.over x.1)
      (mem_representedStableMapNumericalFiber Y d) (stages s) (r := r)
      (u := fun t => borelStageComponent Z s (r t) (u t)) (k := k) (σ := σ)
      (c := c) (hp := fun x => (hspec x).1) (hpr := fun x => (hspec x).2.1)
      (hz := hz)
    rw [hgamma_perm, hgamma_orig]
    simpa only [signC, signInt] using hcoef
  exact geometricBorelDescendantValue_of_stage_scale Y n d v v' k signC hsignC p hp hcoef_stage

open scoped Classical in
/-- Uniqueness of the geometric Borel descendant value turns the value permutation into the
Koszul signed relation between a value and the value of the permuted insertions. -/
theorem geometricBorelDescendantValue_perm_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) (σ : Equiv.Perm (Fin n))
    (r : Fin n → ℕ)
    (u : ∀ t : Fin n, ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) (r t)))
    (k : Fin n → ℕ) (hk : ∀ t : Fin n, k (σ t) = k t)
    (p q : Polynomial ℂ)
    (hstage_perm : ∀
      (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (_mark : ∀ s (x : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n x.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => x)))
      (s : ℕ) (x : representedStableMapNumericalFiber Y d),
      ∃ c : (stages s).P ⟶ (stages s).P,
        complexAnalytification.map c ≫ (stages s).p = (stages s).p ∧
        (∀ t : Fin n, complexAnalytification.map c ≫ (stages s).pr t =
          (stages s).pr (σ t)) ∧
        ∀ (b : Fin n → ℕ) (t : ℕ)
          (hAdeg : (stageCappedCycle (stages s) x b).1 = (t : ℤ))
          (hSdeg : (stageCappedCycle (stages s) x (b ∘ σ)).1 = (t : ℤ)),
          homologyMap ℚ (2 * t) (complexAnalytification.map c)
            (stageEvaluationCycle (stages s) x b t hAdeg) =
          stageEvaluationCycle (stages s) x (b ∘ σ) t hSdeg)
    (hp : IsGeometricBorelDescendantValue Y n d
      (fun t => DirectSum.of (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q))
        (r t) (u t)) k p)
    (hq : IsGeometricBorelDescendantValue Y n d
      (fun t => DirectSum.of (fun q => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) q))
        (r (σ t)) (u (σ t))) k q) :
    q = Polynomial.C ((bulkKoszulSign (fun t => (r t : ℤ)) σ : ℤ) : ℂ) * p := by
  exact geometricBorelDescendantValue_unique Y inj n d _ k q _
    hq (geometricBorelDescendantValue_perm_homogeneous Y n d σ r u k hk p hstage_perm hp)

end HodgeAtoms
