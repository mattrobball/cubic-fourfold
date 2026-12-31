module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.euler_invariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.subring_charpoly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.scalar_first_operator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)

local notation "Effective[" X "]" => ↥(effectiveNumericalCurveClasses (X).structureMap)

local notation "EulerRings[" X "," L "," hL "," s "," m "," hms "," hdeg "]" =>
  (let d := TopologicalSpace.dim (X).scheme
   letI : IsProper ((X).over.left ↘ Base) := AlgebraicGeometry.IsProjective.isProper (f := (X).structureMap)
   letI : SmoothOfRelativeDimension d ((X).over.left ↘ Base) :=
     show SmoothOfRelativeDimension d (X).structureMap from inferInstance
   coefficientRings (F := ℂ) (X).over.left d L hL ℂ m s hms
     (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1))

variable (Y : SmoothProjectiveComplexVariety)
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

/-- For a single smooth projective complex variety, in any complex basis of either the
complexified rational Hodge classes or the Hodge weight-two space, the restricted quantum
Euler operator has a matrix over the finite-homogeneous coefficient subring whose
entrywise image is a scalar-extension matrix of the operator and whose characteristic
polynomial lifts the base-changed characteristic polynomial on the corresponding
transported Hodge subspace. -/
theorem hodgeEulerMatrix_exists (weightTwo : Bool) {JH : Type} [Fintype JH] [DecidableEq JH]
    (basis : Module.Basis JH ℂ
      (show Submodule ℂ _ from
        if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1)) :
    let HC := ⨁ j : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) j
    let completed := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      Effective[Y] (energyOnEffectiveNumericalClasses Y.structureMap A)
    let R := (EulerRings[Y,A,hA,s,m,hms,hdeg]).finiteHomogeneous
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let κ' := scalarFirstEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let hκ := scalarFirstEulerOperator_invariant Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let invariantSpace : {U : Submodule ℂ HC //
        ∀ x ∈ U.baseChange completed, κ' x ∈ U.baseChange completed} :=
      if weightTwo then ⟨(transportedHodgeSpaces Y).2, hκ.2⟩
      else ⟨(transportedHodgeSpaces Y).1, hκ.1⟩
    letI : FiniteDimensional ℂ HC := Module.Finite.of_basis e
    ∃ M : Matrix JH JH R,
      IsScalarExtensionMatrix (k := ℂ) κ (fun j => complexPointULiftToBetti Y.over (basis j).val)
        (M.map R.subtype) ∧
      M.charpoly.map R.subtype =
        baseChangeCharpoly (K := ℂ) (R := completed) (V := HC)
          invariantSpace.val κ' invariantSpace.property := by
  intro HC completed R κ κ' hκ invariantSpace
  have : FiniteDimensional ℂ HC := Module.Finite.of_basis e
  let toX := complexPointULiftToBetti Y.over
  let U := if weightTwo then (hodgeClassSpaces Y).1.2 else (hodgeClassSpaces Y).1.1
  let U' : Submodule ℂ HC := U.map toX.toLinearMap
  let v : JH → HC := fun j => toX (basis j).val
  let b' : Module.Basis JH ℂ U' :=
    basis.map (Submodule.equivMapOfInjective toX.toLinearMap toX.injective U)
  have hb'val : ∀ j, ((b' j) : HC) = v j := fun _ => rfl
  have hU'eq : U' = invariantSpace.val := by
    cases weightTwo
    · exact (congrArg Prod.fst (transportedHodgeSpaces_eq Y)).symm
    · exact (congrArg Prod.snd (transportedHodgeSpaces_eq Y)).symm
  have hκ'pres : ∀ x ∈ U'.baseChange completed, κ' x ∈ U'.baseChange completed := by
    rw [hU'eq]
    exact invariantSpace.property
  have hmem : ∀ j, (1 : completed) ⊗ₜ[ℂ] v j ∈ U'.baseChange completed := by
    intro j
    rw [← hb'val j]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (b' j).property
  let N : Matrix JH JH completed := fun l j =>
    ((b'.baseChange completed).repr
      ((Submodule.toBaseChange.toLinearEquiv completed U').symm
        ⟨κ' ((1 : completed) ⊗ₜ[ℂ] v j), hκ'pres _ (hmem j)⟩)) l
  have hNκ' : ∀ j, κ' ((1 : completed) ⊗ₜ[ℂ] (b' j : HC)) =
      ∑ l, N l j ⊗ₜ[ℂ] (b' l : HC) := by
    intro j
    have hwj : (Submodule.toBaseChange.toLinearEquiv completed U').symm
          ⟨κ' ((1 : completed) ⊗ₜ[ℂ] v j), hκ'pres _ (hmem j)⟩ =
        ∑ l, N l j • (b'.baseChange completed) l :=
      ((b'.baseChange completed).sum_repr _).symm
    have h := congrArg
      (fun y : completed ⊗[ℂ] U' =>
        ((Submodule.toBaseChange.toLinearEquiv completed U') y : completed ⊗[ℂ] HC)) hwj
    simp only [LinearEquiv.apply_symm_apply] at h
    rw [hb'val j, h]
    simp only [map_sum, Submodule.coe_sum,
      Submodule.toBaseChange.toLinearEquiv_apply,
      Submodule.coe_toBaseChange_tmul, Module.Basis.baseChange_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hNscalar : IsScalarExtensionMatrix (k := ℂ) κ v N := by
    intro j
    have h1 := scalarFirstEulerOperator_one_tmul Y A hA s m hms
      φ deg hφ hunit hdeg2 hdeg L e (v j)
    have h2 := hNκ' j
    rw [hb'val j] at h2
    rw [h2] at h1
    apply (TensorProduct.comm ℂ HC completed).injective
    rw [← h1]
    simp only [map_sum, TensorProduct.comm_tmul, hb'val]
  have hWsub : U = (hodgeClassSpaces Y).1.1 ∨ U = (hodgeClassSpaces Y).1.2 := by
    cases weightTwo
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hentries : ∀ l j, N l j ∈ R :=
    (eulerEntriesRestricted Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
      U hWsub JH basis N hNscalar).1
  have hcharU0 :=
    baseChangeCharpoly_eq_matrix_charpoly (K := ℂ) (R := completed) (V := HC)
      U' κ' hκ'pres b' N hNκ'
  have hcharU' := hcharU0.symm
  have hcongr :=
    baseChangeCharpoly_congr (K := ℂ) (R := completed) (V := HC)
      U' invariantSpace.val hU'eq κ' hκ'pres invariantSpace.property
  have hcharTarget := hcharU'.trans hcongr
  exact liftMatrixCharpolyWith (C := completed) R N hentries
    (IsScalarExtensionMatrix (k := ℂ) κ v) hNscalar _ hcharTarget

end HodgeAtoms
