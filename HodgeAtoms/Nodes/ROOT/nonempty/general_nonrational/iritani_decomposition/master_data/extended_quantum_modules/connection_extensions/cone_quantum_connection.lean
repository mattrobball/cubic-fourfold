module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.«cone_bulk_z_euler_core.coneBulkZEulerCompletionMap»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_public.liftQuotientCompletionMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
import TauCeti.Algebra.TensorProduct.BaseChange
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Coalgebra.TensorProduct
import TauCeti.Algebra.DirectSum.Ring

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

set_option cleanup.letToHave false in
/-- Apply the two z-scaled quantum connection formulas in a cone-bulk completion. -/
@[blueprint "cone_bulk_quantum_connection"]
noncomputable def coneBulkQuantumConnection
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (e : Fin (L + 1) → ℕ) (j : Fin (L + 1) → {a : ℕ // 0 < a})
    (κ : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 2)
    (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ) (χ : M →+ ℂ)
    (data : ConeBulkCompletionData ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)) M degM wt d)
    (hdata : data = coneBulkGradedCompletion ℂ (Polynomial ℂ)
      (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2) M degM wt hwt d)
    (A : AlgCat ℂ) (hA : A = degreewiseBulkCoordinateCompletion data.quotData) :
    let H := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    let U := H ⊗[ℂ] A
    (U →ₗ[ℂ] U →ₗ[ℂ] U) → (U → U) × (U → U) := by
  subst hA
  intro H U star
  let A : AlgCat ℂ := degreewiseBulkCoordinateCompletion data.quotData
  let E_idx : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O_idx : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type :=
    TensorProduct ℂ (MvPolynomial E_idx ℂ) (ExteriorAlgebra ℂ (O_idx →₀ ℂ))
  let SM : Type := TensorProduct ℂ (Polynomial ℂ) (AddMonoidAlgebra ℂ M)
  let P : Type := TensorProduct ℂ SM SuperPoly
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra ℂ SuperPoly := Algebra.TensorProduct.instAlgebra
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra ℂ SM := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra ℂ P := Algebra.TensorProduct.instAlgebra
  let f : P →ₗ[ℂ] P := coneBulkCharacterRaw ℂ (Polynomial ℂ) M d χ
  have hweight_supported : ∀ (T : Set M) (m : AddMonoidAlgebra ℂ M),
      m ∈ AddMonoidAlgebra.supported ℂ ℂ T →
      ((AddMonoidAlgebra.weightDerivation χ :
        AddMonoidAlgebra ℂ M →ₗ[ℂ] AddMonoidAlgebra ℂ M) m) ∈
        AddMonoidAlgebra.supported ℂ ℂ T := by
    intro T m hm
    rw [AddMonoidAlgebra.mem_supported'] at hm ⊢
    intro c hc
    rw [show ((AddMonoidAlgebra.weightDerivation χ :
        AddMonoidAlgebra ℂ M →ₗ[ℂ] AddMonoidAlgebra ℂ M) m) =
        AddMonoidAlgebra.weightDerivation χ m from rfl,
      AddMonoidAlgebra.coeff_weightDerivation, hm c hc, mul_zero]
  have hf_apply : ∀ (s : Polynomial ℂ) (m : AddMonoidAlgebra ℂ M) (b : SuperPoly),
      f ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
        (s ⊗ₜ[ℂ] ((AddMonoidAlgebra.weightDerivation χ :
          AddMonoidAlgebra ℂ M →ₗ[ℂ] AddMonoidAlgebra ℂ M) m)) ⊗ₜ[ℂ] b := by
    intro s m b
    show coneBulkCharacterRaw ℂ (Polynomial ℂ) M d χ ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) = _
    rw [coneBulkCharacterRaw_eq]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  have hf_grad : ∀ w x, x ∈ data.grading w → f x ∈ data.grading w := by
    intro w x hx
    obtain ⟨hS_int', hgrad_eq⟩ := data.grading_eq
    rw [hgrad_eq] at hx ⊢
    let GM : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GB : TauCeti.InternalGrading ℂ SuperPoly ℤ :=
      ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (w, p),
        (superPolyBulkFiltration ℂ d).2.1⟩
    let GS_ig : TauCeti.InternalGrading ℂ (Polynomial ℂ) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2), hS_int'⟩
    let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
    refine GSM.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM.tensorProduct GB).piece w).comap f)
      (fun u₁ u₂ hu sm hsm b hb => ?_) hx
    refine GS_ig.tensorProduct_piece_le_of_add_eq GM
      (C := ((GSM.tensorProduct GB).piece w).comap
        (f.comp ((TensorProduct.mk ℂ SM SuperPoly).flip b)))
      (fun v₁ v₂ hv s hs m hm => ?_) hsm
    change f ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) ∈ (GSM.tensorProduct GB).piece w
    rw [hf_apply, ← hu]
    refine TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB ?_ hb
    rw [← hv]
    refine TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM hs ?_
    have hm' : m ∈ AddMonoidAlgebra.supported ℂ ℂ (degM ⁻¹' {v₂}) := hm
    exact hweight_supported (degM ⁻¹' {v₂}) m hm'
  have hf_J : ∀ n x, x ∈ data.J n → f x ∈ data.J n := by
    intro n x hx
    change x ∈ (data.J n).restrictScalars ℂ at hx
    change f x ∈ (data.J n).restrictScalars ℂ
    rw [data.J_eq n] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hxmem =>
      obtain ⟨s, m, b, rfl, hmb⟩ := hxmem
      refine Submodule.subset_span ⟨s,
        (AddMonoidAlgebra.weightDerivation χ :
          AddMonoidAlgebra ℂ M →ₗ[ℂ] AddMonoidAlgebra ℂ M) m, b, ?_, ?_⟩
      · rw [hf_apply]
      · cases hmb with
        | inl hm => exact Or.inl (hweight_supported _ m hm)
        | inr hb => exact Or.inr hb
    | zero =>
      exact @Eq.subst _ (fun y => y ∈ Submodule.span ℂ _) _ _
        (map_zero f).symm (Submodule.zero_mem _)
    | add u v _ _ hu hv =>
      exact (map_add f u v) ▸ Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      exact (map_smul f c u) ▸ Submodule.smul_mem _ c hu
  let z : A := coneBulkZGenerator ℂ M degM wt d data
  let b : {a : ℕ // 0 < a} → A := coneBulkBGenerator ℂ M degM wt d data
  let D : A →ₗ[ℂ] A := liftQuotientCompletionMap data.quotData (fun _ _ => rfl) f hf_grad hf_J
  let Z : A →ₗ[ℂ] A := coneBulkZEulerCompletionMap ℂ M degM wt hwt d data hdata
  let basis := (quantumPoincareBasis Y φ).1
  let coords : U ≃ₗ[ℂ] (Fin (L + 1) → A) :=
    (TensorProduct.comm ℂ H A).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ A) basis.equivFun).trans
        (TensorProduct.piScalarRight ℂ ℂ A (Fin (L + 1))))
  let N := TopologicalSpace.dim Y.over.left
  letI : SmoothOfRelativeDimension N Y.over.hom := inferInstance
  let c₁ := φ.repr (DirectSum.of _ 2 (tangentFirstChernClass Y.over N).2.1)
  let E : U := coords.symm fun i => algebraMap ℂ A (c₁ i : ℂ) + (1 - (e i : ℂ) / 2) • b (j i)
  let κExt : U := (DirectSum.of _ 2 κ) ⊗ₜ[ℂ] (1 : A)
  exact ⟨fun v => coords.symm (fun i => z * D (coords v i)) + star κExt v,
    fun v => coords.symm (fun i => z * (Z (coords v i) +
      ((e i : ℂ) / 2 - (N : ℂ) / 2) • coords v i)) - star E v⟩

end HodgeAtoms
