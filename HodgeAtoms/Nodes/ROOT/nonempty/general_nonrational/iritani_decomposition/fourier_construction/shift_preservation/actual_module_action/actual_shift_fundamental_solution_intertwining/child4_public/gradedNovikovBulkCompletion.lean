module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.coneBulkSuperGrading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.super_poly_bulk_filtration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.Algebra.DirectSum.Ring
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))


/-- The total integer grading on
`(H ⊗_R R[M]) ⊗_R BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))`, with each bulk generator
`b_a` of integer degree `2 - d a` and parity `d a` modulo two, obtained by tensoring the internal
grading on `H`, `AddMonoidAlgebra.gradeBy R degM`, and the integer grading of the bulk algebra. -/
def gradedNovikovBulkGrading (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ)
    (d : {a : ℕ // 0 < a} → ℕ) :
    TauCeti.InternalGrading R
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) ℤ :=
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  (GH.tensorProduct GM).tensorProduct (coneBulkSuperGrading R d)

/-- The descending joint Novikov-weight and bulk-ideal filtration on
`(H ⊗_R R[M]) ⊗_R BulkPoly[R, d]`. -/
def gradedNovikovBulkFiltration (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H]
    (M : Type) [AddCommMonoid M] (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (n : ℕ) :
    Submodule R ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) :=
  Submodule.span R {p |
    ∃ (h : H) (m : AddMonoidAlgebra R M) (b : BulkPoly[R, d]),
      p = (h ⊗ₜ[R] m) ⊗ₜ[R] b ∧
      (m ∈ AddMonoidAlgebra.supported R R {q : M | ((n + 1 : ℕ) : ℝ) ≤ wt q} ∨
       b ∈ (BlowupCoefficientRings.superPolyBulkFiltration R d).1 n)}

/-- The joint Novikov-weight and bulk-ideal filtration is antitone. -/
theorem gradedNovikovBulkFiltration_antitone (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H]
    (M : Type) [AddCommMonoid M] (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) :
    Antitone (gradedNovikovBulkFiltration R H M wt d) := by
  intro m n hmn
  refine Submodule.span_mono ?_
  rintro _ ⟨h, x, b, rfl, hx | hb⟩
  · refine ⟨h, x, b, rfl, Or.inl ?_⟩
    exact AddMonoidAlgebra.supported_mono (fun q hq => by
      change ((m + 1 : ℕ) : ℝ) ≤ wt q
      exact le_trans (by exact_mod_cast Nat.add_le_add_right hmn 1) hq) hx
  · refine ⟨h, x, b, rfl, Or.inr ?_⟩
    have hdesc := (BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.1
    exact antitone_nat_of_succ_le hdesc hmn hb

/-- The graded Novikov and bulk completion of an internally `ℤ`-graded `R`-module `(H, GH)` with
respect to a monoid `(M, degM, wt)` and bulk-variable degrees `d`. -/
def gradedNovikovBulkCompletion (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) : ModuleCat R :=
  NativeFilteredGradedModuleCompletion.completion
    (gradedNovikovBulkGrading R H GH M degM d).piece
    (fun n => (gradedNovikovBulkFiltration R H M wt d n).map
      (TensorProduct.congr (LinearEquiv.refl R _)
        ((BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv)).toLinearMap)
    (fun _ _ hmn => Submodule.map_mono (gradedNovikovBulkFiltration_antitone R H M wt d hmn))

/-- Extract the coefficient in `H` at Novikov degree `q` and bulk monomial `mb` of an element
of the graded Novikov and bulk completion. -/
@[no_expose] def gradedNovikovBulkCoeff (R : Type) [CommRing R]
    (H : Type) [AddCommGroup H] [Module R H] (GH : TauCeti.InternalGrading R H ℤ)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ) (q : M) (mb : BulkIndex[d]) :
    gradedNovikovBulkCompletion R H GH M degM wt d →ₗ[R] H := by
  classical
  let N : ℕ := max (Nat.floor (max 0 (wt q)))
    (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a)) (mb.2.sup fun a => a.1.1) + 1)
  have hker : gradedNovikovBulkFiltration R H M wt d N ≤
      LinearMap.ker (BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb) := by
    rw [gradedNovikovBulkFiltration, Submodule.span_le]
    rintro _ ⟨h, m, b, rfl, hm | hb⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hmq : m.coeff q = 0 := by
        by_contra hne
        have hge : ((N + 1 : ℕ) : ℝ) ≤ wt q :=
          AddMonoidAlgebra.mem_supported.mp hm (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
        have hlt : wt q < ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) := by
          calc wt q ≤ max 0 (wt q) := le_max_right _ _
            _ < (Nat.floor (max 0 (wt q)) : ℝ) + 1 := Nat.lt_floor_add_one _
            _ = ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) := by push_cast; rfl
        have hle : ((Nat.floor (max 0 (wt q)) + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1
        linarith
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h ⊗ₜ[R] m.coeff q) ⊗ₜ[R] _)) = 0
      rw [hmq, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hJB_iff := (BlowupCoefficientRings.superPolyBulkFiltration R d).2.2.2.2.2.2.2.2
      have hsurv :
          (∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N) := by
        constructor
        · intro a
          constructor
          · intro _
            by_cases h0 : mb.1 a = 0
            · omega
            · have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
              have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
                Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
              have hleN : mb.1 a ≤ N := le_trans (le_trans (le_max_right _ _) hle)
                (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
              omega
          · intro hgt
            by_contra h0
            have ha : a ∈ mb.1.support := Finsupp.mem_support_iff.mpr h0
            have hle : max a.1.1 (mb.1 a) ≤ mb.1.support.sup fun a => max a.1.1 (mb.1 a) :=
              Finset.le_sup (f := fun a => max a.1.1 (mb.1 a)) ha
            have hleN : a.1.1 ≤ N := le_trans (le_trans (le_max_left _ _) hle)
              (le_trans (le_trans (le_max_left _ _) (Nat.le_succ _)) (le_max_right _ _))
            omega
        · intro a ha
          have hle : a.1.1 ≤ mb.2.sup fun a => a.1.1 := Finset.le_sup (f := fun a => a.1.1) ha
          have hleN : a.1.1 ≤ N := le_trans hle
            (le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) (le_max_right _ _))
          have hpos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
          exact ⟨by omega, hpos⟩
      have hb0 := (hJB_iff N b).mp hb mb hsurv
      let B := (MvPolynomial.basisMonomials EvenIdx[d] R).tensorProduct
        (Finsupp.basisSingleOne (R := R) : Module.Basis OddIdx[d] R (OddIdx[d] →₀ R)).ExteriorAlgebra
      change (TensorProduct.rid R H) ((TensorProduct.rid R (H ⊗[R] R))
        ((h ⊗ₜ[R] _) ⊗ₜ[R] (B.repr b mb))) = 0
      rw [hb0, TensorProduct.tmul_zero, map_zero, map_zero]
  refine DirectSum.toModule R ℤ H fun w => ?_
  let eP : ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d]) ≃ₗ[R]
      ((H ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkSuperPolynomialAlgebra R (fun a => (d a : ℤ))) :=
    TensorProduct.congr (LinearEquiv.refl R _) ((BlowupCoefficientRings.bulkSuperParityAlgEquiv R d).toLinearEquiv)
  let Gw := (gradedNovikovBulkGrading R H GH M degM d).piece w
  letI : AddCommGroup ↥Gw := Submodule.addCommGroup Gw
  let Jw : Submodule R Gw :=
    ((gradedNovikovBulkFiltration R H M wt d N).map eP.toLinearMap).comap Gw.subtype
  let f : Gw →ₗ[R] H :=
    ((BlowupCoefficientRings.coneTensorCoefficient (R := R) (S := H) (M := M) d q mb).comp
      eP.symm.toLinearMap).comp Gw.subtype
  have hkerw : Jw ≤ LinearMap.ker f := by
    intro x hx
    rcases hx with ⟨y, hy, hyx⟩
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, ← hyx,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hker hy
  let fq : (Gw ⧸ Jw) →ₗ[R] H := Submodule.liftQ Jw f hkerw
  refine LinearMap.comp (σ₁₂ := RingHom.id R) fq ?_
  exact ModuleCat.Hom.hom (CategoryTheory.Limits.limit.π (C := ModuleCat R) _ (Opposite.op N))



end HodgeAtoms
