module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

public section

namespace HodgeAtoms

/-- Permuting homogeneous complex insertions of the complex descendant correlator at
exponent zero multiplies its value by the Koszul sign of the permutation. -/
theorem complexDescendantCorrelator_perm_homogeneous
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (σ : Equiv.Perm (Fin n))
    (r : Fin n → ℕ)
    (γ : ∀ i, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (r i))) :
    complexDescendantCorrelator Y n (fun _ => 0) d
        (fun i => DirectSum.of _ (r (σ i)) (γ (σ i))) =
      ((bulkKoszulSign (fun i => (r i : ℤ)) σ : ℂ)) *
        complexDescendantCorrelator Y n (fun _ => 0) d
          (fun i => DirectSum.of _ (r i) (γ i)) := by
  classical
  set u : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun i => DirectSum.of _ (r i) (γ i) with hudef
  set s : ℂ := ((bulkKoszulSign (fun i => (r i : ℤ)) σ : ℂ)) with hsdef
  set P : Fin n → (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
    fun i => (DirectSum.lof ℂ ℕ _ (r i)).comp (DirectSum.component ℂ ℕ _ (r i)) with hPdef
  set Gσ : _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ :=
    { toFun := fun v => complexDescendantCorrelator Y n (fun _ => 0) d (v ∘ σ)
      map_update_add' := by
        intro _ v i a b
        have hupd : ∀ x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
            (Function.update v i x) ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
          intro x
          funext j
          by_cases hj : σ j = i
          · have hji : j = σ.symm i := by
              rw [← hj]; exact (Equiv.symm_apply_apply σ j).symm
            subst hji
            simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
          · have hne : j ≠ σ.symm i := by
              rintro rfl
              exact hj (Equiv.apply_symm_apply σ i)
            rw [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hne]
            rfl
        show complexDescendantCorrelator Y n (fun _ => 0) d
            ((Function.update v i (a + b)) ∘ σ) =
          complexDescendantCorrelator Y n (fun _ => 0) d
            ((Function.update v i a) ∘ σ) +
          complexDescendantCorrelator Y n (fun _ => 0) d
            ((Function.update v i b) ∘ σ)
        rw [hupd (a + b), hupd a, hupd b, MultilinearMap.map_update_add]
      map_update_smul' := by
        intro _ v i c a
        have hupd : ∀ x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
            (Function.update v i x) ∘ σ = Function.update (v ∘ σ) (σ.symm i) x := by
          intro x
          funext j
          by_cases hj : σ j = i
          · have hji : j = σ.symm i := by
              rw [← hj]; exact (Equiv.symm_apply_apply σ j).symm
            subst hji
            simp only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self]
          · have hne : j ≠ σ.symm i := by
              rintro rfl
              exact hj (Equiv.apply_symm_apply σ i)
            rw [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hne]
            rfl
        show complexDescendantCorrelator Y n (fun _ => 0) d
            ((Function.update v i (c • a)) ∘ σ) =
          (RingHom.id ℂ) c • complexDescendantCorrelator Y n (fun _ => 0) d
            ((Function.update v i a) ∘ σ)
        rw [hupd (c • a), hupd a, MultilinearMap.map_update_smul] } with hGσdef
  set F : _root_.MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ :=
    (Gσ.compLinearMap P) -
      s • (complexDescendantCorrelator Y n (fun _ => 0) d).compLinearMap P with hFdef
  have hF_rat : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      F (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
        0 := by
    intro x
    have hP : (fun i => P i
          ((DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) i)) =
        DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
          (fun i => DirectSum.of _ (r i) ((x i) (r i))) := by
      funext i
      have hcomp : (DirectSum.component ℂ ℕ _ (r i))
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (x i)) =
          rationalToComplexCohomology _ (r i) ((x i) (r i)) := by
        show (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (x i)) (r i) = _
        rw [DirectSum.map_apply]
      show P i (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
          (x i)) =
        DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
          (DirectSum.of _ (r i) ((x i) (r i)))
      rw [hPdef]
      simp only [LinearMap.comp_apply]
      rw [hcomp, DirectSum.map_of] <;> rfl
    rw [hFdef]
    simp only [MultilinearMap.sub_apply, MultilinearMap.smul_apply,
      MultilinearMap.compLinearMap_apply, hP]
    rw [hGσdef]
    show complexDescendantCorrelator Y n (fun _ => 0) d
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
          (fun i => DirectSum.of _ (r (σ i)) ((x (σ i)) (r (σ i))))) -
      s • complexDescendantCorrelator Y n (fun _ => 0) d
        (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
          (fun i => DirectSum.of _ (r i) ((x i) (r i)))) = 0
    rw [complexDescendantCorrelator_rational, complexDescendantCorrelator_rational,
      descendantCorrelators_two_perm_homogeneous Y n d σ r (fun j => (x j) (r j))]
    simp only [hsdef, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast, sub_self]
  have hF0 : F = 0 := by
    have h1 : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
        (complexDescendantCorrelator Y n (fun _ => 0) d - F)
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
          (((descendantCorrelators Y n (fun _ => 0)).2 d x : ℚ) : ℂ) := by
      intro x
      rw [MultilinearMap.sub_apply, hF_rat x, complexDescendantCorrelator_rational, sub_zero]
    have h2 : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
        complexDescendantCorrelator Y n (fun _ => 0) d
          (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x) =
          (((descendantCorrelators Y n (fun _ => 0)).2 d x : ℚ) : ℂ) :=
      fun x => complexDescendantCorrelator_rational Y n (fun _ => 0) d x
    have h3 := (existsUnique_complexDescendantCorrelator Y n (fun _ => 0) d).unique h1 h2
    exact sub_eq_self.mp h3
  have hPu : (fun i => P i (u i)) = u := by
    funext i
    show P i (DirectSum.of _ (r i) (γ i)) = DirectSum.of _ (r i) (γ i)
    rw [hPdef]
    simp only [LinearMap.comp_apply]
    show DirectSum.of (fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (r i) ((DirectSum.of (fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (r i) (γ i)) (r i)) =
      DirectSum.of (fun n => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)) (r i) (γ i)
    congr 1
    exact DFinsupp.single_eq_same
  have hFu : F u = 0 := by simp [hF0]
  have hFu2 : complexDescendantCorrelator Y n (fun _ => 0) d (u ∘ σ) -
      s • complexDescendantCorrelator Y n (fun _ => 0) d u = 0 := by
    have htmp := hFu
    rw [hFdef] at htmp
    simp only [MultilinearMap.sub_apply, MultilinearMap.smul_apply,
      MultilinearMap.compLinearMap_apply, hPu] at htmp
    rw [hGσdef] at htmp
    exact htmp
  calc complexDescendantCorrelator Y n (fun _ => 0) d
        (fun i => DirectSum.of _ (r (σ i)) (γ (σ i)))
      = complexDescendantCorrelator Y n (fun _ => 0) d (u ∘ σ) := rfl
    _ = s • complexDescendantCorrelator Y n (fun _ => 0) d u := sub_eq_zero.mp hFu2
    _ = s * complexDescendantCorrelator Y n (fun _ => 0) d
        (fun i => DirectSum.of _ (r i) (γ i)) := by rw [smul_eq_mul]

end HodgeAtoms
