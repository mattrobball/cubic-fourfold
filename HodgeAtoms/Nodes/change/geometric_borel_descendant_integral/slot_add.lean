module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api
import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b».api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Each degree-`r` component of the geometric Borel descendant integral is the
Betti-to-Borel comparison of the degree-`r` component of the stage-`r` finite
descendant coefficient, independent of the degree bound and compatibility proof. -/
theorem geometricBorelDescendantIntegral_component
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ)
    (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
      IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
    (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages ins a
        (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)))
    (r : ℕ) :
    (geometricBorelDescendantIntegral Y n d ins a stages mark compat) r =
      (HomologicalComplex.homologyMap
        ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages r)
          (fun j => borelStageRestriction (ComplexPoint Y.over) r (ins j)) a) r) := by
  let insertionAt : ∀ s, DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) j)) →ₗ[ℂ]
      DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) :=
    fun s => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      fun j => (DirectSum.lof ℂ ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
            (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
  have hat (s : ℕ) : (fun j => insertionAt s (ins j)) =
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) := by
    funext j
    exact congrArg (fun f => f (ins j))
      ((atStage_eq_atStageMap (ComplexPoint Y.over) s).trans
        (atStageMap_eq_borelStageRestriction (ComplexPoint Y.over) s))
  have hint : geometricBorelDescendantIntegral Y n d ins a stages mark compat =
      ∑ q ∈ Finset.range (stableMapBorelDescendantDegreeBound Y n d
          (fun i => (ins i).support) a + 1),
        DirectSum.of (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) q
          ((HomologicalComplex.homologyMap
            ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit q)).inv q).hom
            ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
              (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
              (mem_representedStableMapNumericalFiber Y d) (stages q)
              (fun j => insertionAt q (ins j)) a) q)) := by
    rw [geometricBorelDescendantIntegral_eq, representedBorelDescendantAssembly_eq]
    exact tequivariantGromovWittenDescendantTheory_apply d (representedStableMapNumericalFiber Y d)
      Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y d) (ComplexPoint Y.over) stages ins a
      (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)
      (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 compat
  change DirectSum.component ℂ ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) r
    (geometricBorelDescendantIntegral Y n d ins a stages mark compat) = _
  rw [hint, map_sum]
  let Hq := fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)
  have hcomponent_of (j : ℕ) (x : Hq j) :
      DirectSum.component ℂ ℕ Hq r (DirectSum.of Hq j x) =
        if h : j = r then Eq.recOn h x else 0 :=
    DirectSum.component.of ℂ r j x
  by_cases hrb : r ≤ stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a
  · rw [Finset.sum_eq_single r]
    · have hx (x : Hq r) :
          DirectSum.component ℂ ℕ Hq r (DirectSum.of Hq r x) = x :=
        (hcomponent_of r x).trans (dite_eq_left rfl)
      refine (hx _).trans ?_
      exact congrArg (fun g =>
        (HomologicalComplex.homologyMap
          ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit r)).inv r).hom
          ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) (stages r) g a) r)) (hat r)
    · intro j _ hj
      exact (hcomponent_of j _).trans (dite_eq_right hj)
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero]
    · have hz : (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d)
          Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages r)
          (fun j => insertionAt r (ins j)) a) r = 0 :=
        (stableMapBorelDescendantDegreeSupport Y n d ins a stages mark).1 r r (by omega) (by omega)
      rw [← hat r, hz, map_zero]
      rfl
    · intro j hj
      have hjr : j ≠ r := by
        have := Finset.mem_range.mp hj
        omega
      exact (hcomponent_of j _).trans (dite_eq_right hjr)

/-- On any fixed geometrically marked family of stages, the geometric Borel descendant
integral is additive in one insertion slot, for any compatibility proofs. -/
theorem geometricBorelDescendantIntegral_slot_add
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v w : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) (i : Fin n)
    (hw : ∀ j, j ≠ i → w j = v j)
    (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
      IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
    (cv : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages v a
        (stableMapBorelDescendantDegreeBound Y n d (fun j => (v j).support) a)))
    (cw : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages w a
        (stableMapBorelDescendantDegreeBound Y n d (fun j => (w j).support) a)))
    (cu : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages (Function.update v i (v i + w i)) a
        (stableMapBorelDescendantDegreeBound Y n d
          (fun j => ((Function.update v i (v i + w i)) j).support) a))) :
    geometricBorelDescendantIntegral Y n d (Function.update v i (v i + w i)) a stages mark cu =
      geometricBorelDescendantIntegral Y n d v a stages mark cv +
        geometricBorelDescendantIntegral Y n d w a stages mark cw := by
  apply DirectSum.ext
  intro r
  rw [DirectSum.add_apply]
  rw [geometricBorelDescendantIntegral_component Y n d (Function.update v i (v i + w i)) a
    stages mark cu r]
  rw [geometricBorelDescendantIntegral_component Y n d v a stages mark cv r]
  rw [geometricBorelDescendantIntegral_component Y n d w a stages mark cw r]
  have hgamma : (fun j => borelStageRestriction (ComplexPoint Y.over) r
        (Function.update v i (v i + w i) j)) =
      Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) r (v j)) i
        (borelStageRestriction (ComplexPoint Y.over) r (v i) +
          borelStageRestriction (ComplexPoint Y.over) r (w i)) := by
    funext j
    by_cases h : j = i
    · subst h
      simp only [Function.update_self, map_add]
    · simp only [Function.update_of_ne h]
  have hgamma_w : (fun j => borelStageRestriction (ComplexPoint Y.over) r (w j)) =
      Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) r (v j)) i
        (borelStageRestriction (ComplexPoint Y.over) r (w i)) := by
    funext j
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h, hw j h]
  have hself : Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) r (v j)) i
      (borelStageRestriction (ComplexPoint Y.over) r (v i)) =
      (fun j => borelStageRestriction (ComplexPoint Y.over) r (v j)) :=
    Function.update_eq_self i _
  have hcoeff := finiteBorelDescendantCoefficient_slot_add d (representedStableMapNumericalFiber Y d)
    Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
    (mem_representedStableMapNumericalFiber Y d) (stages r)
    (fun j => borelStageRestriction (ComplexPoint Y.over) r (v j)) i
    (borelStageRestriction (ComplexPoint Y.over) r (v i))
    (borelStageRestriction (ComplexPoint Y.over) r (w i)) a
  rw [hself] at hcoeff
  rw [hgamma, hgamma_w, hcoeff, DirectSum.add_apply, map_add]
  rfl

/-- Same-stage uniqueness of the finite Borel descendant coefficients for `v` and `w`
yields slot additivity of `IsGeometricBorelDescendantValue` without any cross-stage
compatibility theorem. -/
theorem geometricBorelDescendantValue_add_of_stage_unique
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (v w : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (a : Fin n → ℕ) (i : Fin n) (p q : Polynomial ℂ)
    (hv_uniq : ∀ (s : ℕ)
      (stage₁ stage₂ : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
        (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      (∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage₁.reindex (fun _ : PUnit.{1} => c))) →
      (∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage₂.reindex (fun _ : PUnit.{1} => c))) →
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage₁
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a =
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage₂
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a)
    (hw_uniq : ∀ (s : ℕ)
      (stage₁ stage₂ : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
        (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      (∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage₁.reindex (fun _ : PUnit.{1} => c))) →
      (∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (stage₂.reindex (fun _ : PUnit.{1} => c))) →
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage₁
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (w j)) a =
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) stage₂
          (fun j => borelStageRestriction (ComplexPoint Y.over) s (w j)) a)
    (hp : IsGeometricBorelDescendantValue Y n d v a p)
    (hq : IsGeometricBorelDescendantValue Y n d w a q)
    (hw : ∀ j, j ≠ i → w j = v j) :
    IsGeometricBorelDescendantValue Y n d (Function.update v i (v i + w i)) a (p + q) := by
  obtain ⟨⟨stages_v, mark_v, cv₀, _⟩, hp_all⟩ := hp
  obtain ⟨⟨stages_w, mark_w, cw₀, _⟩, hq_all⟩ := hq
  let insertionAt : ∀ s, DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Y.over) j)) →ₗ[ℂ]
      DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) :=
    fun s => DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s))
      fun j => (DirectSum.lof ℂ ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) j).comp
        (if h : s ≤ j then
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
            (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
        else
          let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
          (LinearEquiv.ofBijective
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
            (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
  have hat (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (s : ℕ) :
      (fun j => insertionAt s (ins j)) =
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (ins j)) := by
    funext j
    exact congrArg (fun f => f (ins j))
      ((atStage_eq_atStageMap (ComplexPoint Y.over) s).trans
        (atStageMap_eq_borelStageRestriction (ComplexPoint Y.over) s))
  have hcv : ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
        (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))),
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages v a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (v j).support) a)) := by
    intro stages mark s t r hst hr
    have hs := congrArg (fun z => z r) (hv_uniq s (stages s) (stages_v s) (mark s) (mark_v s))
    have ht := congrArg (fun z => z r) (hv_uniq t (stages t) (stages_v t) (mark t) (mark_v t))
    have h1 := cv₀ s t r hst hr
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (v j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (v j)) a) r
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages_v t)
          (fun j => insertionAt t (v j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages_v s)
        (fun j => insertionAt s (v j)) a) r at h1
    rw [hat v t, hat v s] at h1 ⊢
    rw [ht, hs]
    exact h1
  have hcw : ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
        (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))),
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages w a
          (stableMapBorelDescendantDegreeBound Y n d (fun j => (w j).support) a)) := by
    intro stages mark s t r hst hr
    have hs := congrArg (fun z => z r) (hw_uniq s (stages s) (stages_w s) (mark s) (mark_w s))
    have ht := congrArg (fun z => z r) (hw_uniq t (stages t) (stages_w t) (mark t) (mark_w t))
    have h1 := cw₀ s t r hst hr
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (w j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (w j)) a) r
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages_w t)
          (fun j => insertionAt t (w j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages_w s)
        (fun j => insertionAt s (w j)) a) r at h1
    rw [hat w t, hat w s] at h1 ⊢
    rw [ht, hs]
    exact h1
  have hcoeff_add (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
        n s (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (s : ℕ) :
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages s)
          (fun j => borelStageRestriction (ComplexPoint Y.over) s
            (Function.update v i (v i + w i) j)) a =
        finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) (stages s)
            (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) a +
          finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y d) (stages s)
            (fun j => borelStageRestriction (ComplexPoint Y.over) s (w j)) a := by
    have hgamma : (fun j => borelStageRestriction (ComplexPoint Y.over) s
          (Function.update v i (v i + w i) j)) =
        Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) i
          (borelStageRestriction (ComplexPoint Y.over) s (v i) +
            borelStageRestriction (ComplexPoint Y.over) s (w i)) := by
      funext j
      by_cases h : j = i
      · subst h; simp only [Function.update_self, map_add]
      · simp only [Function.update_of_ne h]
    have hgamma_w : (fun j => borelStageRestriction (ComplexPoint Y.over) s (w j)) =
        Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) i
          (borelStageRestriction (ComplexPoint Y.over) s (w i)) := by
      funext j
      by_cases h : j = i
      · subst h; simp only [Function.update_self]
      · simp only [Function.update_of_ne h, hw j h]
    have hself : Function.update (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) i
        (borelStageRestriction (ComplexPoint Y.over) s (v i)) =
        (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) :=
      Function.update_eq_self i _
    have h := finiteBorelDescendantCoefficient_slot_add d (representedStableMapNumericalFiber Y d)
      Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y d) (stages s)
      (fun j => borelStageRestriction (ComplexPoint Y.over) s (v j)) i
      (borelStageRestriction (ComplexPoint Y.over) s (v i))
      (borelStageRestriction (ComplexPoint Y.over) s (w i)) a
    rw [hself] at h
    rw [hgamma, hgamma_w, h]
  have hcu : ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s
        (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))),
      (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages (Function.update v i (v i + w i)) a
          (stableMapBorelDescendantDegreeBound Y n d
            (fun j => ((Function.update v i (v i + w i)) j).support) a)) := by
    intro stages mark s t r hst hr
    have hv1 := hcv stages mark s t r hst hr
    have hw1 := hcw stages mark s t r hst hr
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (Function.update v i (v i + w i) j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (Function.update v i (v i + w i) j)) a) r
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (v j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (v j)) a) r at hv1
    change cohomologyMap ℂ r (finiteModelInclusion PUnit s t hst)
        ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (stages t)
          (fun j => insertionAt t (w j)) a) r) =
      (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun j => insertionAt s (w j)) a) r at hw1
    rw [hat _ t, hat _ s] at hv1 hw1 ⊢
    rw [hcoeff_add stages t, hcoeff_add stages s, DirectSum.add_apply, DirectSum.add_apply,
      map_add, hv1, hw1]
  have heval : ∀ (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
        n s (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
      (cu : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d stages (Function.update v i (v i + w i)) a
          (stableMapBorelDescendantDegreeBound Y n d
            (fun j => ((Function.update v i (v i + w i)) j).support) a))),
      Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (p + q) =
        geometricBorelDescendantIntegral Y n d (Function.update v i (v i + w i)) a stages mark cu := by
    intro stages mark cu
    rw [geometricBorelDescendantIntegral_slot_add Y n d v w a i hw stages mark
      (hcv stages mark) (hcw stages mark) cu]
    rw [← hp_all stages mark (hcv stages mark), ← hq_all stages mark (hcw stages mark)]
    exact map_add _ p q
  exact ⟨⟨stages_v, mark_v, hcu stages_v mark_v,
    heval stages_v mark_v (hcu stages_v mark_v)⟩, heval⟩

end HodgeAtoms
