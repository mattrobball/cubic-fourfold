module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps.api
public import Mathlib.Algebra.Polynomial.Basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.super_tensor_finite_setup
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.required_data.finite_coordinate_maps_public.finiteCoordinateInjectionData

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings FiniteCoordinateMapPrerequisite

/-- The native polynomial substitution preserves the total homogeneous pieces,
and the inverse image of every target filtration ideal contains a source filtration step. -/
theorem novikovBulkRawFiltration
    {M C : Type} [AddCommMonoid M] [AddCommMonoid C]
    (g : M →+ ℤ) (energy : M →+ ℝ) (henergy : ∀ β, 0 ≤ energy β)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (κ : M →+ C) (hdeg : ∀ β, degC (κ β) = g β)
    (hfinite : ∀ B : ℝ, {β | wt (κ β) ≤ B}.Finite)
    (L : ℕ) (e : Fin L → ℕ) (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin L → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hdegree : ∀ i, d (j i) = e i)
    (target : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) C degC wt d) :
    let RzM := Polynomial ℂ ⊗[ℂ] AddMonoidAlgebra ℂ M
    let Eτ := {i : Fin L // Even (e i)}
    let Oτ := {i : Fin L // Odd (e i)}
    let Pτ := MvPolynomial Eτ ℂ ⊗[ℂ] ExteriorAlgebra ℂ (Oτ →₀ ℂ)
    let U := RzM ⊗[ℂ] Pτ
    let bulkBasis := (MvPolynomial.basisMonomials Eτ ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := Oτ)).ExteriorAlgebra
    let uBasis := ((Polynomial.basisMonomials ℂ).tensorProduct
      (AddMonoidAlgebra.basis M ℂ)).tensorProduct bulkBasis
    let degree (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) :=
      2 * (m.1.1 : ℤ) + g m.1.2 + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
    let GU (w : ℤ) : Submodule ℂ U := Submodule.span ℂ (uBasis '' {m | degree m = w})
    let H : Ideal U := Ideal.span (Set.range fun i => (1 : RzM) ⊗ₜ[ℂ] natBulkGenerator ℂ e i)
    let IU (k : ℕ) : Ideal U :=
      Ideal.span (uBasis '' {m | ((k + 1 : ℕ) : ℝ) ≤ energy m.1.2}) ⊔ H ^ (k + 1)
    let φ := Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id ℂ (Polynomial ℂ))
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ κ))
      (finiteCoordinateInjectionData e d j hj hdegree)
    (∀ w (p : GU w), φ p.1 ∈ target.grading w) ∧
      (∀ N, ∃ K, ∀ p ∈ IU K, φ p ∈ target.J N) := by
  classical
  intro RzM Eτ Oτ Pτ U bulkBasis uBasis degree GU H IU φ
  obtain ⟨_, _, _, _, _, hIU, _, _, _, _⟩ :=
    superTensorFiniteSetup_fin (R := ℂ) g energy henergy L e
  let bulkMap := finiteCoordinateInjectionData e d j hj hdegree
  have hmonomial (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) :
      φ (uBasis m) =
        (Polynomial.basisMonomials ℂ m.1.1 ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (κ m.1.2) 1) ⊗ₜ[ℂ] bulkMap (bulkBasis m.2) := by
    simp [φ, uBasis, bulkMap, Module.Basis.tensorProduct_apply',
      AddMonoidAlgebra.mapDomainAlgHom_apply]
  constructor
  · obtain ⟨hzInternal, htarget⟩ := target.grading_eq
    let GZ : TauCeti.InternalGrading ℂ (Polynomial ℂ) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2), hzInternal⟩
    let GC : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ C) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ degC, AddMonoidAlgebra.gradeBy.isInternal degC⟩
    let P' := MvPolynomial {a : {k : ℕ // 0 < k} // Even (d a)} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({a : {k : ℕ // 0 < k} // Odd (d a)} →₀ ℂ)
    let GB : TauCeti.InternalGrading ℂ P' ℤ :=
      ⟨fun w => ⨆ ε : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, ε),
        (superPolyBulkFiltration ℂ d).2.1⟩
    intro w p
    rw [htarget]
    have hle : GU w ≤ (((GZ.tensorProduct GC).tensorProduct GB).piece w).comap φ.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m, hm, rfl⟩
      change degree m = w at hm
      change φ (uBasis m) ∈ ((GZ.tensorProduct GC).tensorProduct GB).piece w
      rw [hmonomial, ← hm]
      have hz : Polynomial.basisMonomials ℂ m.1.1 ∈ GZ.piece (2 * (m.1.1 : ℤ)) := by
        change Polynomial.basisMonomials ℂ m.1.1 ∈
          AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2) (2 * (m.1.1 : ℤ))
        simpa [Polynomial.coe_basisMonomials, nsmul_eq_mul, mul_comm] using
          (AddMonoidAlgebra.single_mem_gradeBy (multiplesHom ℤ 2) m.1.1 (1 : ℂ))
      have hc : AddMonoidAlgebra.single (κ m.1.2) (1 : ℂ) ∈ GC.piece (g m.1.2) := by
        rw [← hdeg]
        exact AddMonoidAlgebra.single_mem_gradeBy degC (κ m.1.2) 1
      let bdeg := CountableSuperPolynomialAlgebra.monomialBidegree e m.2
      have hb : bulkBasis m.2 ∈ CountableSuperPolynomialAlgebra.homogeneousComponent ℂ e bdeg :=
        Submodule.subset_span ⟨m.2, rfl, rfl⟩
      have hb' : bulkMap (bulkBasis m.2) ∈ GB.piece bdeg.1 :=
        (le_iSup (fun ε => CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (bdeg.1, ε))
          bdeg.2) (finiteCoordinateInjectionData_homogeneousComponent_preservation
            e d j hj hdegree bdeg _ hb)
      exact TauCeti.InternalGrading.tmul_mem_tensorProduct (GZ.tensorProduct GC) GB
        (TauCeti.InternalGrading.tmul_mem_tensorProduct GZ GC hz hc) hb'
    exact hle p.property
  · intro N
    let E' := {a : {k : ℕ // 0 < k} // Even (d a)}
    let O' := {a : {k : ℕ // 0 < k} // Odd (d a)}
    let je : Eτ ↪ E' :=
      ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let jo : Oτ ↪ O' :=
      ⟨fun i => ⟨j i.1, hdegree i.1 ▸ i.2⟩, fun _ _ h =>
        Subtype.ext (hj (congrArg Subtype.val h))⟩
    let renameMonomial (m : (Eτ →₀ ℕ) × Finset Oτ) :=
      (m.1.embDomain je, m.2.map jo)
    let surviving : Set ((E' →₀ ℕ) × Finset O') :=
      {mb | (∀ a : E', (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
                (N + 1 < a.1.1 → mb.1 a = 0)) ∧
              (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)}
    have hsurv : surviving.Finite := (superPolyBulkFiltration ℂ d).2.2.2.2.2.2.2.1 N
    have hinj : Function.Injective renameMonomial := by
      intro x y hxy
      exact Prod.ext (Finsupp.embDomain_injective je (congrArg Prod.fst hxy))
        (Finset.map_injective jo (congrArg Prod.snd hxy))
    have hfiniteBulk : (renameMonomial ⁻¹' surviving).Finite :=
      Set.Finite.preimage hinj.injOn hsurv
    obtain ⟨K₀, hK₀⟩ :=
      ((hfinite ((N + 1 : ℕ) : ℝ)).image energy).bddAbove
    obtain ⟨K₁, hK₁⟩ := exists_nat_gt K₀
    obtain ⟨K₂, hK₂⟩ :=
      (hfiniteBulk.image fun m => m.1.degree + m.2.card).bddAbove
    let K := max K₁ K₂
    have hkill (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ))
        (hm : ¬ (energy m.1.2 < ((K + 1 : ℕ) : ℝ) ∧
          m.2.1.degree + m.2.2.card < K + 1)) :
        φ (uBasis m) ∈ target.J N := by
      change φ (uBasis m) ∈ (target.J N).restrictScalars ℂ
      rw [target.J_eq N, hmonomial]
      apply Submodule.subset_span
      refine ⟨_, _, _, rfl, ?_⟩
      by_cases hcurve : wt (κ m.1.2) ≤ ((N + 1 : ℕ) : ℝ)
      · right
        apply ((superPolyBulkFiltration ℂ d).2.2.2.2.2.2.2.2 N _).2
        intro mb hmb
        have hσ := (finiteCoordinateInjectionData_basis e d j hj hdegree m.2).1
        change bulkMap (bulkBasis m.2) = _ at hσ
        rw [hσ]
        have hne : renameMonomial m.2 ≠ mb := by
          intro heq
          have hbound := hK₂ ⟨m.2, show renameMonomial m.2 ∈ surviving from heq ▸ hmb, rfl⟩
          change m.2.1.degree + m.2.2.card ≤ K₂ at hbound
          apply hm
          refine ⟨?_, Nat.lt_succ_of_le (hbound.trans (le_max_right K₁ K₂))⟩
          have hbound' := hK₀ ⟨m.1.2, hcurve, rfl⟩
          have hK' : (K₁ : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
            exact_mod_cast (le_max_left K₁ K₂).trans (Nat.le_succ _)
          exact (hbound'.trans_lt hK₁).trans_le hK'
        rw [map_zsmul_unit, Module.Basis.repr_self]
        have hcoeff : (Finsupp.single (renameMonomial m.2) (1 : ℂ)) mb = 0 := by
          simp [Finsupp.single_apply, hne]
        rw [Finsupp.smul_apply, hcoeff, smul_zero]
      · left
        apply AddMonoidAlgebra.mem_supported.mpr
        intro m' hm'
        have heq : m' = κ m.1.2 :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hm')
        exact heq.symm ▸ le_of_lt (lt_of_not_ge hcurve)
    refine ⟨K, fun p hp => ?_⟩
    let I := (target.J N).restrictScalars ℂ
    have hsp : p ∈ Submodule.span ℂ (uBasis '' (↑(uBasis.repr p).support : Set _)) :=
      uBasis.mem_span_repr_support p
    have hle : Submodule.span ℂ (uBasis '' (↑(uBasis.repr p).support : Set _)) ≤
        I.comap φ.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      exact hkill m (fun ⟨hE, hD⟩ =>
        (Finsupp.mem_support_iff.mp hm) ((hIU K p).mp hp m hE hD))
    exact hle hsp

end HodgeAtoms
