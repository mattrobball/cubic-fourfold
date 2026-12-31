module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_rank_trivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_free_line
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct BigOperators

namespace HodgeAtoms

open QRR

/-- If every positive Chern character class of every weight part of `V` vanishes, then the twist
exponent of `V` is zero. -/
theorem twistExponent_eq_zero_of_chernCharacter_pos_zero (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (hV : ∀ (α : W) (l : ℕ), l ≠ 0 → QRR.bundleChernCharacter F (V α) l = 0) :
    QRR.twistExponent F V = 0 := by
  apply Polynomial.ext
  intro l
  rw [Polynomial.coeff_zero]
  by_cases hl : l ≤ TopologicalSpace.dim F.over.left
  · rw [QRR.twistExponent_coeff_le (F := F) (V := V) hW l hl]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hl0 : l = 0
    · subst l
      simp [QRR.twistParameter]
    · simp [hV α l hl0]
  · exact QRR.cohomology_eq_zero F (2 * l) (by omega) _
      (QRR.twistExponent_coeff_mem (F := F) (V := V) l)

/-- If every positive Chern character class of every weight part of `V` vanishes, then
`c(V)^{-1} = 1`. -/
theorem twistCohomologyClass_neg_one_eq_one_of_chernCharacter_pos_zero
    (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme)
    (hV : ∀ (α : W) (l : ℕ), l ≠ 0 → QRR.bundleChernCharacter F (V α) l = 0) :
    QRR.twistCohomologyClass F hW V (-1) = 1 := by
  rw [QRR.twistCohomologyClass_eq_sum (F := F) (V := V) hW (-1)]
  have hexp : QRR.twistExponent F V = 0 :=
    twistExponent_eq_zero_of_chernCharacter_pos_zero F hW V hV
  rw [hexp, smul_zero]
  rw [Finset.sum_eq_single 0
    (fun b _ hb => by rw [zero_pow hb, smul_zero])
    (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos (TopologicalSpace.dim F.over.left))) h)]
  simp

/-- If every positive Chern character class of every weight part of `V` vanishes, then the
inverse twist class `c(V)^{-1} = ∏_α ẽ_α(V_α)` is `1`. -/
theorem invTwistCohomologyClass_eq_one (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (hV : ∀ (α : W) (l : ℕ), l ≠ 0 → QRR.bundleChernCharacter F (V α) l = 0) :
    QRR.invTwistCohomologyClass F hW V = 1 := by
  rw [QRR.invTwistCohomologyClass_def (F := F) (V := V) hW]
  have htw := twistCohomologyClass_neg_one_eq_one_of_chernCharacter_pos_zero F hW V hV
  rw [Finset.sum_eq_single 0
    (fun b _ hb => by
      simp only [htw, Polynomial.coeff_one, if_neg hb, TensorProduct.tmul_zero])
    (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos (TopologicalSpace.dim F.over.left))) h)]
  simp only [htw, Nat.cast_zero, neg_zero, LaurentPolynomial.T_zero,
    Polynomial.coeff_one_zero]
  exact Algebra.TensorProduct.one_def.symm

/-- For a single weight `α ≠ 0` and the trivial line bundle in that weight, the equivariant
Euler class is the weight factor `(α λ)`. -/
theorem equivariantEulerClass_free_singleton (F : SmoothProjectiveComplexVariety) (α : ℤ)
    (hW : 0 ∉ ({α} : Finset ℤ)) :
    QRR.equivariantEulerClass F hW
      (fun _ : ({α} : Finset ℤ) => FiniteLocallyFreeSheaf.free F.scheme PUnit) =
    QRR.equivariantEulerFactor α 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing F) := by
  classical
  have hV : ∀ (β : ({α} : Finset ℤ)) (l : ℕ), l ≠ 0 →
      QRR.bundleChernCharacter F
        ((fun _ : ({α} : Finset ℤ) => FiniteLocallyFreeSheaf.free F.scheme PUnit) β) l = 0 :=
    fun _ l hl => bundleChernCharacter_free_punit_zero F l hl
  rw [QRR.equivariantEulerClass_def (F := F) (V := _) hW]
  rw [invTwistCohomologyClass_eq_one F hW _ hV]
  have hprod : (∏ β : ({α} : Finset ℤ),
      QRR.equivariantEulerFactor (β : ℤ)
        (QRR.bundleRank F ((fun _ : ({α} : Finset ℤ) =>
          FiniteLocallyFreeSheaf.free F.scheme PUnit) β) : ℤ)) =
      QRR.equivariantEulerFactor α 1 := by
    have huniv : (Finset.univ : Finset ({α} : Finset ℤ)) =
        {⟨α, Finset.mem_singleton_self α⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp x.2)
    rw [huniv, Finset.prod_singleton']
    simp [bundleRank_free_punit]
  rw [hprod]
  have hsmul : (QRR.equivariantEulerFactor α 1 : LaurentPolynomial ℂ) •
      (1 : LaurentPolynomial ℂ ⊗[ℂ] QRR.CohomologyRing F) =
      QRR.equivariantEulerFactor α 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing F) := by
    have hmap : algebraMap (LaurentPolynomial ℂ)
        (LaurentPolynomial ℂ ⊗[ℂ] QRR.CohomologyRing F)
        (QRR.equivariantEulerFactor α 1) =
        QRR.equivariantEulerFactor α 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing F) := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      simp
    exact (Algebra.algebraMap_eq_smul_one (R := LaurentPolynomial ℂ)
      (A := LaurentPolynomial ℂ ⊗[ℂ] QRR.CohomologyRing F)
      (QRR.equivariantEulerFactor α 1)).symm.trans hmap
  exact hsmul

/-- For a space `F` with trivial `ℂˣ`-action and a scalar `a`, the class
`a · λ` is the image of `a · T 1 ⊗ 1` under the canonical `ℂ[λ, λ⁻¹]`-algebra map. -/
theorem isLocalizedLaurentClass_scalar_lambda (F : Type) [TopologicalSpace F] (a : ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    IsLocalizedLaurentClass F
      (a • (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)))
      (a • localizedLambda F) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let H := HomogeneousParameterLocalization ℂ
  have hX_mem : (MvPolynomial.X true : MvPolynomial Bool ℂ) ∈
      Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨MvPolynomial.X_ne_zero true, 1,
      MvPolynomial.isHomogeneous_X ℂ true⟩
  have hlamH_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) H (MvPolynomial.X true)) :=
    IsLocalization.map_units H ⟨_, hX_mem⟩
  let uH : Hˣ := hlamH_unit.unit
  let powHomH : Multiplicative ℤ →* H :=
    { toFun := fun n => ((uH ^ n.toAdd : Hˣ) : H)
      map_one' := by
        change ((uH ^ (1 : Multiplicative ℤ).toAdd : Hˣ) : H) = 1
        rw [toAdd_one, zpow_zero, Units.val_one]
      map_mul' := fun m n => by
        change ((uH ^ (m * n).toAdd : Hˣ) : H) =
          ((uH ^ m.toAdd : Hˣ) : H) * ((uH ^ n.toAdd : Hˣ) : H)
        rw [toAdd_mul, zpow_add, Units.val_mul] }
  let lamH : LaurentPolynomial ℂ →ₐ[ℂ] H :=
    AddMonoidAlgebra.lift ℂ H ℤ powHomH
  have hlamH_T : lamH (LaurentPolynomial.T (1 : ℤ)) =
      algebraMap (MvPolynomial Bool ℂ) H (MvPolynomial.X true) := by
    change AddMonoidAlgebra.lift ℂ H ℤ powHomH
      (LaurentPolynomial.T (1 : ℤ)) = _
    rw [show LaurentPolynomial.T (1 : ℤ) =
      AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) from rfl]
    rw [AddMonoidAlgebra.lift_single]
    simp only [one_smul]
    change ((uH ^ (Multiplicative.ofAdd (1 : ℤ)).toAdd : Hˣ) : H) = _
    rw [toAdd_ofAdd, zpow_one]
    simpa [uH] using hlamH_unit.unit_spec
  let lam : LaurentPolynomial ℂ →ₐ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
    ((Algebra.ofId H (LocalizedBorelLoopCohomology F ℂ)).restrictScalars ℂ).comp lamH
  have hlam_apply : ∀ x : LaurentPolynomial ℂ,
      lam x = algebraMap H (LocalizedBorelLoopCohomology F ℂ) (lamH x) := by
    intro x
    rfl
  have hlam_T : lam (LaurentPolynomial.T (1 : ℤ)) = localizedLambda F := by
    rw [hlam_apply, hlamH_T]
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) H
      (LocalizedBorelLoopCohomology F ℂ), ← localizedLambda_def]
  have hcomm : ∀ (x : LaurentPolynomial ℂ) (y : OrdinaryCohomologyRing F ℂ),
      Commute (lam x) (embedOrdinaryToLocalized F y) := by
    intro x y
    rw [hlam_apply]
    exact Algebra.commutes (R := H)
      (A := LocalizedBorelLoopCohomology F ℂ) (lamH x)
      (embedOrdinaryToLocalized F y)
  let h : (LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[ℂ]
      LocalizedBorelLoopCohomology F ℂ :=
    Algebra.TensorProduct.lift lam (embedOrdinaryToLocalized F) hcomm
  have h_tmul : ∀ (p : LaurentPolynomial ℂ) (b : OrdinaryCohomologyRing F ℂ),
      h (p ⊗ₜ[ℂ] b) = lam p * embedOrdinaryToLocalized F b := by
    intro p b
    exact Algebra.TensorProduct.lift_tmul lam (embedOrdinaryToLocalized F)
      hcomm p b
  have h_one : h (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
      localizedLambda F := by
    rw [h_tmul, hlam_T, map_one, mul_one]
  rw [isLocalizedLaurentClass_def]
  refine ⟨h, h_one, ?_, ?_⟩
  · intro b
    rw [h_tmul, map_one lam, one_mul]
  · have hsm := h.map_smul' a
      (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ))
    calc h (a • (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)))
        = a • h (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := hsm
      _ = a • localizedLambda F := by rw [h_one]

/-- The `X` fixed-component normal-weight conjunct for the master space: the equivariant Euler
class of the trivial weight-`(-1)` line on `X` is `-λ`. -/
theorem isLocalizedLaurentClass_masterNormalFactorX (X : SmoothProjectiveComplexVariety) :
    IsLocalizedLaurentClass (ComplexPoint X.over)
      (QRR.equivariantEulerClass X (by decide)
        (fun _ : ({-1} : Finset ℤ) => FiniteLocallyFreeSheaf.free X.scheme PUnit))
      (masterNormalFactorX X.over 0) := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  have hW : (0 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
  have hE : QRR.equivariantEulerClass X hW
      (fun _ : ({-1} : Finset ℤ) => FiniteLocallyFreeSheaf.free X.scheme PUnit) =
      -(LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : QRR.CohomologyRing X)) := by
    rw [equivariantEulerClass_free_singleton X (-1) hW]
    have hfac : QRR.equivariantEulerFactor (-1 : ℤ) 1 = - LaurentPolynomial.T 1 := by
      rw [QRR.equivariantEulerFactor_def]
      simp
    rw [hfac, TensorProduct.neg_tmul]
  have hY : masterNormalFactorX X.over 0 = - localizedLambda (ComplexPoint X.over) := by
    rw [masterNormalFactorX_def]
    simp
  rw [hE, hY, isLocalizedLaurentClass_def]
  have h := isLocalizedLaurentClass_scalar_lambda (ComplexPoint X.over) (-1 : ℂ)
  rw [isLocalizedLaurentClass_def] at h
  obtain ⟨φ, hφlam, hφord, hφx⟩ := h
  refine ⟨φ, hφlam, hφord, ?_⟩
  rw [map_neg, hφlam]

/-- The `Z` fixed-component free-weight-`(+1)` line conjunct for the master space: the
equivariant Euler class of the trivial weight-`1` line on `Z` is `λ`. -/
theorem isLocalizedLaurentClass_masterNormalFactorZPos
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    IsLocalizedLaurentClass (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
      (QRR.equivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 (by decide)
        (fun _ : ({1} : Finset ℤ) =>
          FiniteLocallyFreeSheaf.free (masterCenterNormalData X I r hr hcodim).1.scheme PUnit))
      (masterNormalFactorZPos X.over I 0) := by
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI : ContinuousSMul ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  have hW : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  have hE : QRR.equivariantEulerClass (masterCenterNormalData X I r hr hcodim).1 hW
      (fun _ : ({1} : Finset ℤ) =>
        FiniteLocallyFreeSheaf.free (masterCenterNormalData X I r hr hcodim).1.scheme PUnit) =
      (LaurentPolynomial.T 1 ⊗ₜ[ℂ]
        (1 : QRR.CohomologyRing (masterCenterNormalData X I r hr hcodim).1)) := by
    rw [equivariantEulerClass_free_singleton (masterCenterNormalData X I r hr hcodim).1
      (1 : ℤ) hW]
    have hfac : QRR.equivariantEulerFactor (1 : ℤ) 1 = LaurentPolynomial.T 1 := by
      rw [QRR.equivariantEulerFactor_def]
      simp
    rw [hfac]
  have hY : masterNormalFactorZPos X.over I 0 =
      localizedLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) := by
    rw [masterNormalFactorZPos_def]
    simp
  rw [hE, hY]
  show IsLocalizedLaurentClass
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    (LaurentPolynomial.T 1 ⊗ₜ[ℂ]
      (1 : OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ))
    (localizedLambda (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  rw [isLocalizedLaurentClass_def]
  have h := isLocalizedLaurentClass_scalar_lambda
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (1 : ℂ)
  rw [isLocalizedLaurentClass_def] at h
  obtain ⟨φ, hφlam, hφord, hφx⟩ := h
  refine ⟨φ, hφlam, hφord, ?_⟩
  exact hφlam

end HodgeAtoms
