module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Polynomial
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The characteristic polynomials of the scalar-first Euler operator restricted to `A_Y` and
to `V_Y` have all their coefficients in the finite homogeneous subring `R_Y` of the coefficient
rings for the same data. -/
theorem charpoly_coeff_mem_finiteHomogeneous
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    :
    haveI : FiniteDimensional ℂ
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      Module.Finite.of_basis e
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
      change IsProper Y.structureMap
      exact IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension d Y.structureMap
      infer_instance
    let k : {i : Fin (s + 1) // m < i.val} → ℕ := fun i => Classical.choose (hdeg i.val i.property)
    let hk : ∀ i, 2 ≤ k i := fun i => (Classical.choose_spec (hdeg i.val i.property)).1
    let I := Option {i : Fin (s + 1) // m < i.val}
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energy := energyOnEffectiveNumericalClasses Y.structureMap A
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries I ℂ) M energy
    let RY : Subring Cbar :=
      (coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms k hk).finiteHomogeneous
    let f : Cbar[X] := baseChangeCharpoly (K := ℂ) (R := Cbar)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).1
        (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).1
    let g : Cbar[X] := baseChangeCharpoly (K := ℂ) (R := Cbar)
        (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
        (transportedHodgeSpaces Y).2
        (scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2
    ∀ i : ℕ, f.coeff i ∈ RY ∧ g.coeff i ∈ RY := by
  classical
  intro d k hk I M energy Cbar RY f g
  let _ : Module.Finite ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis e
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ T n
  let HC' : ℕ → Type := fun r =>
    ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
  let toX : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ] X := complexPointULiftToBetti Y.over
  let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let κ' := scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  have _ : Module.Finite ℂ (⨁ r : ℕ, HC' r) := Module.Finite.equiv toX.symm
  have main : ∀ (W : Submodule ℂ (⨁ r : ℕ, HC' r)),
      (W = (hodgeClassSpaces Y).1.1 ∨ W = (hodgeClassSpaces Y).1.2) →
      ∀ (hκ' : ∀ x ∈ (W.map toX.toLinearMap).baseChange Cbar,
          κ' x ∈ (W.map toX.toLinearMap).baseChange Cbar) (n : ℕ),
        (baseChangeCharpoly (K := ℂ) (R := Cbar) (W.map toX.toLinearMap) κ' hκ').coeff n ∈ RY := by
    intro W hW hκ' n
    let SW := W.map toX.toLinearMap
    let J := Fin (Module.finrank ℂ W)
    let b : Module.Basis J ℂ W := Module.finBasis ℂ W
    let eW : W ≃ₗ[ℂ] SW := toX.submoduleMap W
    let bS : Module.Basis J ℂ SW := b.map eW
    let E := Submodule.toBaseChange.toLinearEquiv Cbar SW
    let b' : Module.Basis J Cbar (Cbar ⊗[ℂ] SW) := Algebra.TensorProduct.basis Cbar bS
    have hmem : ∀ j, κ' ((1 : Cbar) ⊗ₜ[ℂ] (bS j : X)) ∈ SW.baseChange Cbar := fun j =>
      hκ' _ (Submodule.tmul_mem_baseChange_of_mem _ (bS j).2)
    let N : Matrix J J Cbar := fun l j => b'.repr (E.symm ⟨_, hmem j⟩) l
    have hN : ∀ j, κ' ((1 : Cbar) ⊗ₜ[ℂ] (bS j : X)) =
        ∑ l, N l j • ((1 : Cbar) ⊗ₜ[ℂ] (bS l : X)) := by
      intro j
      have h1 := congrArg (fun y => ((E y : SW.baseChange Cbar) : Cbar ⊗[ℂ] X))
        (b'.sum_repr (E.symm ⟨_, hmem j⟩))
      simp only [LinearEquiv.apply_symm_apply, map_sum, map_smul, Submodule.coe_sum,
        Submodule.coe_smul] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      change ((Submodule.toBaseChange Cbar SW (b' l)) : Cbar ⊗[ℂ] X) = _
      rw [Algebra.TensorProduct.basis_apply, Submodule.coe_toBaseChange_tmul]
    have hN' : ∀ j, κ' ((1 : Cbar) ⊗ₜ[ℂ] (bS j : X)) =
        ∑ l, N l j • ((1 : Cbar) ⊗ₜ[ℂ] (bS l : X)) := hN
    have hNt : ∀ j, κ' ((1 : Cbar) ⊗ₜ[ℂ] (bS j : X)) =
        ∑ l, N l j ⊗ₜ[ℂ] (bS l : X) := by
      intro j
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hN j
    rw [baseChangeCharpoly_eq_matrix_charpoly SW κ' hκ' bS N hNt]
    have hk' : ∀ y : Cbar ⊗[ℂ] X,
        κ' y = (TensorProduct.comm ℂ Cbar X).symm (κ (TensorProduct.comm ℂ Cbar X y)) :=
      fun y => rfl
    have hbS : ∀ j, (bS j : X) = toX (b j : ⨁ r : ℕ, HC' r) := fun j => rfl
    have hScalar : IsScalarExtensionMatrix (k := ℂ) κ (fun j => toX (b j : ⨁ r : ℕ, HC' r)) N := by
      intro j
      have h := hN' j
      simp only [hbS] at h
      rw [hk', TensorProduct.comm_tmul] at h
      apply (TensorProduct.comm ℂ Cbar X).symm.injective
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.comm_symm_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hE := (eulerEntriesRestricted Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e W hW J b N hScalar).2.1
    by_cases hn : n ≤ Fintype.card J
    · have := hE (Fintype.card J - n) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hn] at this
      convert this using 3 <;> congr
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)]
      exact RY.zero_mem
  intro i
  have ht1 : (transportedHodgeSpaces Y).1 =
      ((hodgeClassSpaces Y).1.1.map (complexPointULiftToBetti Y.over).toLinearMap) := by
    rw [transportedHodgeSpaces_eq Y]
  have ht2 : (transportedHodgeSpaces Y).2 =
      ((hodgeClassSpaces Y).1.2.map (complexPointULiftToBetti Y.over).toLinearMap) := by
    rw [transportedHodgeSpaces_eq Y]
  refine ⟨?_, ?_⟩
  · have hκ1 := (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).1
    rw [ht1] at hκ1
    have h := main (hodgeClassSpaces Y).1.1 (Or.inl rfl) hκ1 i
    change (baseChangeCharpoly (K := ℂ) (R := Cbar)
      (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
      (transportedHodgeSpaces Y).1 κ'
      (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).1).coeff i ∈ RY
    simpa only [ht1] using h
  · have hκ2 := (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2
    rw [ht2] at hκ2
    have h := main (hodgeClassSpaces Y).1.2 (Or.inr rfl) hκ2 i
    change (baseChangeCharpoly (K := ℂ) (R := Cbar)
      (V := (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
      (transportedHodgeSpaces Y).2 κ'
      (scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2).coeff i ∈ RY
    simpa only [ht2] using h

/-- A polynomial over a ring whose coefficients all lie in a subring lifts to a polynomial over
that subring. -/
theorem exists_polynomial_lift_of_coeff_mem
    {R : Type*} [CommRing R] (S : Subring R) (p : Polynomial R)
    (hp : ∀ i, p.coeff i ∈ S) :
    ∃ q : Polynomial S, q.map S.subtype = p := by
  classical
  let q : Polynomial S :=
    ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.C (⟨p.coeff j, hp j⟩ : S) * Polynomial.X ^ j
  refine ⟨q, ?_⟩
  ext i
  rw [Polynomial.coeff_map]
  have hcoeff : q.coeff i =
      if h : i < p.natDegree + 1 then (⟨p.coeff i, hp i⟩ : S) else 0 := by
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial S),
        (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, Polynomial.coeff_add, ih]
    dsimp only [q]
    rw [hsum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_range.mpr h) hi
    · apply Finset.sum_eq_zero
      intro j hj
      have hjle : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : j ≠ i := by omega
      have hne' : i ≠ j := Ne.symm hne
      simp [hne']
  rw [hcoeff]
  split_ifs with h
  · simp
  · push_neg at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

end HodgeAtoms


