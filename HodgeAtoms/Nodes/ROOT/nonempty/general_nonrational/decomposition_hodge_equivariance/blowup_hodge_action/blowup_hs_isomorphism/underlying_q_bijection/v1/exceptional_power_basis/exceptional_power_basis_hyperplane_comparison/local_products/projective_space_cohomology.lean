module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Data.Int.Range
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Rational singular cohomology of the standard complex projective space fiber. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.local_products.projective_space_cohomology"]
theorem exceptional_power_basis_hyperplane_comparison_projective_space_cohomology
    (r : ℕ) (hr : 2 ≤ r) :
    ConnectedSpace (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) ∧
    (∀ d, Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d)) ∧
    (∀ d, Module.finrank ℚ
      (Cohomology ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d) =
        if ∃ a : Fin r, d = 2 * a.val then 1 else 0) := by
  classical
  have finiteOfEquiv {M N : Type} [AddCommGroup M] [Module ℚ M]
      [AddCommGroup N] [Module ℚ N] (e : M ≃ₗ[ℚ] N)
      (hM : Module.Finite ℚ M) : Module.Finite ℚ N := by
    letI := hM
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  have cohoEquiv (d : ℕ) :
      Cohomology ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d ≃ₗ[ℚ]
        (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d := by
    let e := HodgeAtoms.cochainModelComparison ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))) d
    refine LinearEquiv.ofBijective e.hom.hom ?_
    constructor
    · intro x y hxy
      have hx : e.inv (e.hom x) = x := by
        simpa using congrArg (fun f => f x) e.hom_inv_id
      have hy : e.inv (e.hom y) = y := by
        simpa using congrArg (fun f => f y) e.hom_inv_id
      calc
        x = e.inv (e.hom x) := hx.symm
        _ = e.inv (e.hom y) := congrArg e.inv hxy
        _ = y := hy
    · intro y
      refine ⟨e.inv y, ?_⟩
      simpa using congrArg (fun f => f y) e.inv_hom_id
  have tauFinite (d : ℕ) :
      Module.Finite ℚ ((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d) := by
    by_cases h : Even d ∧ d ≤ 2 * (r - 1)
    · rcases h with ⟨⟨i, hiEven⟩, hbound⟩
      have hi : i ≤ r - 1 := by omega
      let e : ↥((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology
          (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * i)) ≃ₗ[ℚ] ℚ :=
        TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℚ
          (ModuleCat.of ℚ ℚ) (n := r - 1) (i := i) hi
      have hfinite : Module.Finite ℚ
          ↥((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * i)) :=
        finiteOfEquiv e.symm (Module.Finite.self ℚ)
      have hfinite' : Module.Finite ℚ
          ↥((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (i + i)) := by
        rw [← two_mul]
        exact hfinite
      exact hiEven.symm ▸ hfinite'
    · have hzero : IsZero
          ((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d) := by
        rcases not_and_or.mp h with hodd | hlarge
        · exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (Nat.not_even_iff_odd.mp hodd)
        · exact TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) (by omega)
      letI : Subsingleton
          ((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d) :=
        ModuleCat.subsingleton_of_isZero hzero
      letI : Fintype
          ((TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d) :=
        Fintype.ofSubsingleton (0 : (TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d)
      exact Module.Finite.of_finite
  refine ⟨?_, ?_, ?_⟩
  · letI : PathConnectedSpace (TauCeti.ComplexProjectiveSpace (r - 1)) :=
        TauCeti.ComplexProjectiveSpace.instPathConnectedSpace (r - 1)
    infer_instance
  · intro d
    let e := cohoEquiv d
    exact finiteOfEquiv e.symm (tauFinite d)
  · intro d
    have hcond : (∃ a : Fin r, d = 2 * a.val) ↔ Even d ∧ d ≤ 2 * (r - 1) := by
      constructor
      · rintro ⟨a, ha⟩
        constructor
        · exact ⟨a.val, by omega⟩
        · omega
      · rintro ⟨⟨k, hk⟩, hd⟩
        have hklt : k < r := by omega
        refine ⟨⟨k, hklt⟩, ?_⟩
        simpa using (show d = 2 * k by omega)
    rw [(cohoEquiv d).finrank_eq]
    by_cases hp : ∃ a : Fin r, d = 2 * a.val
    · rw [if_pos hp]
      have hq : Even d ∧ d ≤ 2 * (r - 1) := hcond.mp hp
      simpa [hq] using
        (TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (n := r - 1) ℚ d)
    · rw [if_neg hp]
      have hnq : ¬ (Even d ∧ d ≤ 2 * (r - 1)) := fun hq => hp (hcond.mpr hq)
      simpa [hnq] using
        (TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (n := r - 1) ℚ d)

end HodgeAtoms
