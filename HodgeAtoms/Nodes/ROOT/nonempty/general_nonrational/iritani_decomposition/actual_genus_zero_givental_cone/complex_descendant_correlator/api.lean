module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

open scoped Classical in
/-- Complex descendants on rational insertions agree with rational descendants. -/
@[blueprint "complex_descendant_correlator_rational"]
theorem complexDescendantCorrelator_rational (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (k : Fin n → ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ) :
    complexDescendantCorrelator Y n k d
      (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        ((descendantCorrelators Y n k).2 d x : ℚ) := by
  exact (existsUnique_complexDescendantCorrelator Y n k d).choose_spec.1 x

/-- Vanishing of the rational descendant correlator on all homogeneous rational insertions
of fixed degrees `e` implies vanishing of the complex descendant correlator on all
homogeneous complex insertions of the same degrees. -/
@[blueprint "HodgeAtoms.complexDescendantCorrelator_eq_zero_of_rational_homogeneous_vanishing"]
theorem complexDescendantCorrelator_eq_zero_of_rational_homogeneous_vanishing
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (e : Fin n → ℕ)
    (hrat : ∀ a : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (e i)),
      (descendantCorrelators Y n b).2 d (fun i => DirectSum.of _ (e i) (a i)) = 0)
    (c : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (e i))) :
    complexDescendantCorrelator Y n b d (fun i => DirectSum.of _ (e i) (c i)) = 0 := by
  let G := complexDescendantCorrelator Y n b d
  let P : ∀ i, OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun i => (DirectSum.lof ℂ ℕ _ (e i)).comp (DirectSum.component ℂ ℕ _ (e i))
  let change := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  have hGprop : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      G (change ∘ x) = ((descendantCorrelators Y n b).2 d x : ℚ) := by
    intro x
    exact complexDescendantCorrelator_rational Y n b d x
  have h2 : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      (G.compLinearMap P) (change ∘ x) = 0 := by
    intro x
    rw [MultilinearMap.compLinearMap_apply]
    have htuple : (fun i => P i ((change ∘ x) i)) =
        change ∘ (fun i => DirectSum.of _ (e i) ((x i) (e i))) := by
      funext i
      simp only [Function.comp_apply, P, LinearMap.comp_apply, change,
        DirectSum.map_of]
      rfl
    rw [htuple]
    show G (change ∘ (fun i => DirectSum.of _ (e i) ((x i) (e i)))) = 0
    rw [complexDescendantCorrelator_rational, hrat (fun i => (x i) (e i))]
    norm_cast
  have hHprop : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      (G - G.compLinearMap P) (change ∘ x) = ((descendantCorrelators Y n b).2 d x : ℚ) := by
    intro x
    rw [sub_apply, h2 x, sub_zero]
    exact hGprop x
  have hHG : G - G.compLinearMap P = G :=
    (existsUnique_complexDescendantCorrelator Y n b d).unique hHprop hGprop
  have hcomp0 : G.compLinearMap P = 0 := sub_eq_self.mp hHG
  have hfix : ∀ i, P i (DirectSum.of _ (e i) (c i)) = DirectSum.of _ (e i) (c i) := by
    intro i
    change (DirectSum.lof ℂ ℕ
        (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (e i))
        ((DirectSum.component ℂ ℕ
          (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (e i))
          ((DirectSum.lof ℂ ℕ
            (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (e i)) (c i))) =
      (DirectSum.lof ℂ ℕ
        (fun n : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (e i)) (c i)
    rw [DirectSum.component.lof_self]
  have htuplec : (fun i => P i (DirectSum.of _ (e i) (c i))) =
      (fun i => DirectSum.of _ (e i) (c i)) := funext hfix
  show G (fun i => DirectSum.of _ (e i) (c i)) = 0
  rw [← htuplec, ← MultilinearMap.compLinearMap_apply, hcomp0]
  rfl

end HodgeAtoms
