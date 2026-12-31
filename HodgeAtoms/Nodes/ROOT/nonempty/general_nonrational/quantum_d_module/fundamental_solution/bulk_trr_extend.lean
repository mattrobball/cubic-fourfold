module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A multilinear identity for numerical descendants on homogeneous rational
inputs extends to the same degrees over the complex numbers. -/
theorem complexDescendantCorrelator_eq_of_homogeneous_rational
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (p : Fin n → ℕ)
    (ν : effectiveNumericalCurveClasses Y.structureMap) (d : Fin n → ℕ)
    (M : MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ)
    (hr : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      (∀ i, ∃ z, x i = DirectSum.of _ (d i) z) →
      ((descendantCorrelators Y n p).2 ν x : ℂ) =
        M (DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘ x))
    (y : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hy : ∀ i, ∃ z, y i = DirectSum.of _ (d i) z) :
    complexDescendantCorrelator Y n p ν y = M y := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let P : Fin n → H →ₗ[ℂ] H :=
    fun i => (DirectSum.lof ℂ ℕ _ (d i)).comp (DirectSum.component ℂ ℕ _ (d i))
  let c := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  let C := complexDescendantCorrelator Y n p ν
  let G := C - C.compLinearMap P + M.compLinearMap P
  have hg : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      G (c ∘ x) = ((descendantCorrelators Y n p).2 ν x : ℂ) := by
    intro x
    let v : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ :=
      fun i => DirectSum.of _ (d i) (x i (d i))
    have hP : (fun i => P i ((c ∘ x) i)) = c ∘ v := by
      funext i
      simp only [P, LinearMap.comp_apply, Function.comp_apply, c, v, DirectSum.map_of]
      rfl
    have hh := hr v (fun i => ⟨_, rfl⟩)
    unfold G C
    rw [add_apply, sub_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.compLinearMap_apply, hP]
    unfold c
    rw [complexDescendantCorrelator_rational, complexDescendantCorrelator_rational,
      ← hh, sub_add_cancel]
  have he : G = C := (existsUnique_complexDescendantCorrelator Y n p ν).unique
    hg (complexDescendantCorrelator_rational Y n p ν)
  have hp : (fun i => P i (y i)) = y := by
    funext i
    obtain ⟨z,hz⟩ := hy i
    rw [hz]
    simp only [P, LinearMap.comp_apply, DirectSum.lof_eq_of]
    congr 1
    exact DFinsupp.single_eq_same
  have h := congrArg (fun f => f y) (show C = G from he.symm)
  change C y = G y at h
  unfold G at h
  rw [add_apply, sub_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.compLinearMap_apply, hp, sub_self, zero_add] at h
  exact h

end HodgeAtoms
