module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_novikov_coefficient
public import Mathlib.Algebra.Polynomial.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_raw_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_series_tensor_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations_public.EventualDegreewiseProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps_public.finiteCoordinateInjectionData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.NovikovSeries.Grading

public section

open CategoryTheory
open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Unique substitution into the target completion, with evaluations by the
eventual signed finite sums in every homogeneous quotient. -/
def NovikovBulkSubstitutionProperty
    {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
    (g : M →+ ℤ) (energy : M →+ ℝ)
    (L : ℕ) (e : Fin L → ℕ)
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (pieces : ℤ → Submodule ℂ R)
    (grading : GradedAlgebra pieces)
    (even : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (parity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin L → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (κ : M →+ C)
    (target : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) C degC wt d)
    (T : AlgCat ℂ) : Prop :=
    let τDegree : Fin L → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin L → ZMod 2 := fun i => (e i : ZMod 2)
    letI := grading
    let source := (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.1
    let q := target.quotientData
    let Eτ := {i : Fin L // Even (e i)}
    let Oτ := {i : Fin L // Odd (e i)}
    let Index := (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)
    let coeff (m : Index) (x : source) : ℂ :=
      let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
      if h : ∀ i : WithBot (Fin L),
          Option.elim i 0 τParity = 1 → zBulkSignedExponent e m i ≤ 1 then
        zBulkSignedNovikovCoefficient R pieces e even parity w m h x
      else 0
    let bulkBasis := (MvPolynomial.basisMonomials Eτ ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := Oτ)).ExteriorAlgebra
    let bulkMap := FiniteCoordinateMapPrerequisite.finiteCoordinateInjectionData e d j hj hdegree
    let curveBasis := (Polynomial.basisMonomials ℂ).tensorProduct (AddMonoidAlgebra.basis C ℂ)
    let monomial (m : Index) := curveBasis (m.1.1, κ m.1.2) ⊗ₜ[ℂ] bulkMap (bulkBasis m.2)
    ∀ hT : target.algebra = T,
      let hEq : degreewiseBulkCoordinateCompletion q = T := target.algebra_eq.symm.trans hT
      let asCompletion (x : T) : degreewiseBulkCoordinateCompletion q := hEq.symm ▸ x
      ∃! F : source →+* T,
        EventualDegreewiseProjection q asCompletion (fun x m => coeff m x • monomial m) F

set_option cleanup.letToHave false in
/-- The signed substitution property is the unique ring-map characterization
by eventual signed sums in each homogeneous quotient. -/
theorem novikovBulkSubstitutionProperty_def
    {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
    (g : M →+ ℤ) (energy : M →+ ℝ)
    (L : ℕ) (e : Fin L → ℕ)
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (pieces : ℤ → Submodule ℂ R)
    (grading : GradedAlgebra pieces)
    (even : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (parity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin L → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (κ : M →+ C)
    (target : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) C degC wt d)
    (T : AlgCat ℂ) :
    NovikovBulkSubstitutionProperty g energy L e R pieces grading even parity d j hj hdegree
      degC wt κ target T =
    (let τDegree : Fin L → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin L → ZMod 2 := fun i => (e i : ZMod 2)
    letI := grading
    let source := (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.1
    let q := target.quotientData
    let Eτ := {i : Fin L // Even (e i)}
    let Oτ := {i : Fin L // Odd (e i)}
    let Index := (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)
    let coeff (m : Index) (x : source) : ℂ :=
      let w := 2 * (m.1.1 : ℤ) + g m.1.2 +
        (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
      if h : ∀ i : WithBot (Fin L),
          Option.elim i 0 τParity = 1 → zBulkSignedExponent e m i ≤ 1 then
        zBulkSignedNovikovCoefficient R pieces e even parity w m h x
      else 0
    let bulkBasis := (MvPolynomial.basisMonomials Eτ ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := Oτ)).ExteriorAlgebra
    let bulkMap := FiniteCoordinateMapPrerequisite.finiteCoordinateInjectionData e d j hj hdegree
    let curveBasis := (Polynomial.basisMonomials ℂ).tensorProduct (AddMonoidAlgebra.basis C ℂ)
    let monomial (m : Index) := curveBasis (m.1.1, κ m.1.2) ⊗ₜ[ℂ] bulkMap (bulkBasis m.2)
    ∀ hT : target.algebra = T,
      let hEq : degreewiseBulkCoordinateCompletion q = T := target.algebra_eq.symm.trans hT
      let asCompletion (x : T) : degreewiseBulkCoordinateCompletion q := hEq.symm ▸ x
      ∃! F : source →+* T,
        EventualDegreewiseProjection q asCompletion (fun x m => coeff m x • monomial m) F) := by
  rfl

set_option cleanup.letToHave false in
/-- The graded native substitution on abstract curve monoids is uniquely
determined by its finite degreewise target quotients. -/
theorem novikovBulkSubstitution_native_unique
    {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
    (g : M →+ ℤ) (energy : M →+ ℝ)
    (henergy : ∀ β, 0 ≤ energy β)
    (henergyFin : ∀ B : ℝ, {β | energy β < B}.Finite)
    (L : ℕ) (e : Fin L → ℕ)
    (R : Subalgebra ℂ (TauCeti.NovikovSeries ℂ M energy))
    (hR : R = ESeries.finiteDegreeSubalgebra (R := ℂ) g energy)
    (pieces : ℤ → Submodule ℂ R)
    (hpieces : pieces = fun w => (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap)
    (grading : GradedAlgebra pieces)
    (even : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (parity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin L → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (κ : M →+ C) (hdeg : ∀ m, degC (κ m) = g m)
    (hfinite : ∀ B : ℝ, {m | wt (κ m) ≤ B}.Finite)
    (target : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) C degC wt d)
    (T : AlgCat ℂ) :
    NovikovBulkSubstitutionProperty g energy L e R pieces grading even parity d j hj hdegree degC wt κ target T := by
  subst R
  subst pieces
  unfold NovikovBulkSubstitutionProperty
  intro τDegree τParity source q Eτ Oτ Index coeff
    bulkBasis bulkMap curveBasis monomial hT hEq asCompletion
  classical
  let R := ESeries.finiteDegreeSubalgebra (R := ℂ) g energy
  let pieces : ℤ → Submodule ℂ R :=
    fun w => (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
  let RzM := Polynomial ℂ ⊗[ℂ] AddMonoidAlgebra ℂ M
  let Bulk := MvPolynomial Eτ ℂ ⊗[ℂ] ExteriorAlgebra ℂ (Oτ →₀ ℂ)
  letI : Ring RzM := Algebra.TensorProduct.instRing
  letI : Algebra ℂ RzM := Algebra.TensorProduct.instAlgebra
  letI : Ring Bulk := Algebra.TensorProduct.instRing
  letI : Algebra ℂ Bulk := Algebra.TensorProduct.instAlgebra
  let U := RzM ⊗[ℂ] Bulk
  letI : Ring U := Algebra.TensorProduct.instRing
  letI : Algebra ℂ U := Algebra.TensorProduct.instAlgebra
  let ub := ((Polynomial.basisMonomials ℂ).tensorProduct (AddMonoidAlgebra.basis M ℂ)).tensorProduct
    bulkBasis
  let degree (m : Index) := 2 * (m.1.1 : ℤ) + g m.1.2 +
    (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
  let GU (w : ℤ) : Submodule ℂ U := Submodule.span ℂ (ub '' {m | degree m = w})
  let H : Ideal U := Ideal.span (Set.range fun i => (1 : RzM) ⊗ₜ[ℂ] natBulkGenerator ℂ e i)
  let IU (n : ℕ) : Ideal U :=
    Ideal.span (ub '' {m | ((n + 1 : ℕ) : ℝ) ≤ energy m.1.2}) ⊔ H ^ (n + 1)
  let KU (w : ℤ) (n : ℕ) : Submodule ℂ (GU w) :=
    ((IU n).restrictScalars ℂ).comap (GU w).subtype
  have admissible := zBulkSignedExponent_admissible (M := M) e
  obtain ⟨_, _, qU, equiv, hIU, htrunc⟩ := zBulkSeriesTensorCompletion
    g energy henergy henergyFin L e grading even parity admissible
  let raw := Algebra.TensorProduct.map
    (Algebra.TensorProduct.map (AlgHom.id ℂ (Polynomial ℂ))
      (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ κ)) bulkMap
  have hraw (m : Index) : raw (ub m) = monomial m := by
    simp [raw, ub, monomial, curveBasis, Module.Basis.tensorProduct_apply',
      AddMonoidAlgebra.mapDomainAlgHom_apply]
  obtain ⟨hgraded, hfiltered⟩ :=
    novikovBulkRawFiltration g energy henergy degC wt κ hdeg hfinite L e d j hj hdegree target
  let visible (n : ℕ) (m : Index) : Prop :=
    energy m.1.2 < ((n + 1 : ℕ) : ℝ) ∧ m.2.1.degree + m.2.2.card < n + 1
  have hvisible (n : ℕ) (m : Index) (hm : ¬visible n m) : ub m ∈ IU n := by
    apply (hIU n (ub m)).mpr
    intro m' hE hD
    have hne : m ≠ m' := by
      rintro rfl
      exact hm ⟨hE, hD⟩
    change ub.repr (ub m) m' = 0
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  let _ : GradedAlgebra pieces := grading
  have hSigned (m : Index) : ∀ i : WithBot (Fin L),
      Option.elim i 0 τParity = 1 → zBulkSignedExponent e m i ≤ 1 :=
    zBulkSignedExponent_admissible e m
  have hCoeff (m : Index) (x : source) :
      coeff m x = (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
        (degree m) (zBulkSignedExponent e m) (hSigned m) x).1.coeff m.1.2 := by
    dsimp only [coeff]
    rw [dite_eq_left (hSigned m), zBulkSignedNovikovCoefficient_apply]
  let seriesMap : source →+* degreewiseBulkCoordinateCompletion qU := equiv.toRingHom
  have hcut (w : ℤ) (n : ℕ) (x : source) : ∃ s : Finset Index,
      (∀ m, m ∈ s ↔ degree m = w ∧ visible n m) ∧
      ∃ a : GU w, a.val = ∑ m ∈ s, coeff m x • ub m ∧
        (qU.quotientTower w).limπ n (degreewiseCompletionComponent qU (seriesMap x) w) =
          TauCeti.ModuleTower.quotientsπ (KU w) (qU.kernel_antitone w) n a := by
    obtain ⟨s, hs, a, ha, hp⟩ := htrunc w n x
    refine ⟨s, hs, a, ?_, hp⟩
    rw [ha]
    exact Finset.sum_congr rfl (fun m _ => congrArg (fun c : ℂ => c • ub m) (hCoeff m x).symm)
  have hmono (m : Index) : ub m ∈ GU (degree m) :=
    Submodule.subset_span ⟨m, rfl, rfl⟩
  obtain ⟨F, hF⟩ := cofinalGradedCompletionMap_truncations (A := source) (I := Index)
    qU q raw hgraded hfiltered seriesMap ub degree hmono visible hvisible coeff hcut
  have hterms : (fun (x : source) (m : Index) => coeff m x • raw (ub m)) =
      fun x m => coeff m x • monomial m := by
    funext x m
    rw [hraw]
  rw [hterms] at hF
  have finish := existsUnique_eventualDegreewiseProjection
    (R := ℂ) (A := source) (I := Index) q T hEq
  refine finish (fun x m => coeff m x • monomial m) ?_
  exact ⟨F, hF⟩

end HodgeAtoms
