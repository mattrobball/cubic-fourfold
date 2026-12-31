module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.localized_laurent_class_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.is_unit_localized_lambda
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import Mathlib.Algebra.Polynomial.Laurent

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- `X true` viewed as an element of the submonoid of nonzero homogeneous polynomials of
`ℂ[λ, z]`. -/
noncomputable def laurentXSubmonoidElement :
    Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
  ⟨MvPolynomial.X true, Submonoid.subset_closure
    ⟨MvPolynomial.X_ne_zero true, 1, MvPolynomial.isHomogeneous_X ℂ true⟩⟩

/-- The unit of the homogeneous parameter localization given by the degree-one homogeneous
polynomial `X true` of `ℂ[λ, z]`. -/
noncomputable def laurentUnit :
    (HomogeneousParameterLocalization ℂ)ˣ :=
  (IsLocalization.map_units (HomogeneousParameterLocalization ℂ)
    laurentXSubmonoidElement).unit

/-- The value of `laurentUnit` is the image of the homogeneous variable `X true`. -/
theorem laurentUnit_val :
    ((laurentUnit : (HomogeneousParameterLocalization ℂ)ˣ) :
        HomogeneousParameterLocalization ℂ) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X true) := by
  change ((IsLocalization.map_units (HomogeneousParameterLocalization ℂ)
    laurentXSubmonoidElement).unit : HomogeneousParameterLocalization ℂ) = _
  exact (IsLocalization.map_units (HomogeneousParameterLocalization ℂ)
    laurentXSubmonoidElement).unit_spec

/-- The monoid homomorphism `Multiplicative ℤ →* H` sending `n` to `u ^ n.toAdd`, where `u` is
the unit `laurentUnit`. -/
noncomputable def laurentIntegerPowers :
    Multiplicative ℤ →* HomogeneousParameterLocalization ℂ :=
  { toFun := fun n => ((laurentUnit ^ n.toAdd :
      (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ)
    map_one' := by
      change ((laurentUnit ^ (1 : Multiplicative ℤ).toAdd :
        (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) = 1
      rw [toAdd_one, zpow_zero, Units.val_one]
    map_mul' := fun m n => by
      change ((laurentUnit ^ (m * n).toAdd :
          (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) =
        ((laurentUnit ^ m.toAdd :
          (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) *
        ((laurentUnit ^ n.toAdd :
          (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ)
      rw [toAdd_mul, zpow_add, Units.val_mul] }

/-- The `ℂ`-algebra homomorphism `ℂ[λ, λ⁻¹] → H` sending `λ` to the image of `X true` in the
homogeneous parameter localization. -/
noncomputable def laurentToH :
    LaurentPolynomial ℂ →ₐ[ℂ] HomogeneousParameterLocalization ℂ :=
  AddMonoidAlgebra.lift ℂ (HomogeneousParameterLocalization ℂ) ℤ laurentIntegerPowers

/-- `laurentToH` sends `T 1` to the image of `X true`. -/
theorem laurentToH_T_one :
    laurentToH (LaurentPolynomial.T 1) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X true) := by
  change AddMonoidAlgebra.lift ℂ (HomogeneousParameterLocalization ℂ) ℤ laurentIntegerPowers
      (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp only [one_smul]
  change ((laurentUnit ^ (Multiplicative.ofAdd (1 : ℤ)).toAdd :
    (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) = _
  rw [toAdd_ofAdd, zpow_one]
  exact laurentUnit_val

/-- The `ℂ`-algebra homomorphism `ℂ[λ, λ⁻¹] → H^*_{T×ℂˣ}(F; ℂ)_loc` sending `λ` to the
equivariant parameter of a trivial `ℂˣ`-space `F`. -/
noncomputable def laurentLambdaHom (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    LaurentPolynomial ℂ →ₐ[ℂ] LocalizedBorelLoopCohomology F ℂ := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  exact ((Algebra.ofId (HomogeneousParameterLocalization ℂ)
    (LocalizedBorelLoopCohomology F ℂ)).restrictScalars ℂ).comp laurentToH

/-- `laurentLambdaHom` sends `T 1` to `localizedLambda`. -/
theorem laurentLambdaHom_T_one (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    laurentLambdaHom F (LaurentPolynomial.T 1) = localizedLambda F := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  change algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ) (laurentToH (LaurentPolynomial.T 1)) =
    localizedLambda F
  rw [laurentToH_T_one, ← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
    (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ),
    ← localizedLambda_def F]

/-- The canonical `ℂ`-algebra homomorphism from `ℂ[λ, λ⁻¹] ⊗ H^*(F; ℂ)` to the localized Borel
loop cohomology of a trivial `ℂˣ`-space `F`, sending `λ` to the equivariant parameter and
`H^*(F; ℂ)` by the usual embedding. -/
noncomputable def laurentTensorHom (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[ℂ]
      LocalizedBorelLoopCohomology F ℂ := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hcomm : ∀ (x : LaurentPolynomial ℂ) (y : OrdinaryCohomologyRing F ℂ),
      Commute (laurentLambdaHom F x) (embedOrdinaryToLocalized F y) := by
    intro x y
    change Commute (algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ) (laurentToH x))
      (embedOrdinaryToLocalized F y)
    exact Algebra.commutes (R := HomogeneousParameterLocalization ℂ)
      (A := LocalizedBorelLoopCohomology F ℂ) (laurentToH x)
      (embedOrdinaryToLocalized F y)
  exact Algebra.TensorProduct.lift (laurentLambdaHom F) (embedOrdinaryToLocalized F) hcomm

/-- The value of `laurentTensorHom` on a pure tensor. -/
theorem laurentTensorHom_tmul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (p : LaurentPolynomial ℂ) (b : OrdinaryCohomologyRing F ℂ),
      laurentTensorHom F (p ⊗ₜ[ℂ] b) =
        laurentLambdaHom F p * embedOrdinaryToLocalized F b := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro p b
  unfold laurentTensorHom
  rw [Algebra.TensorProduct.lift_tmul]

/-- `laurentTensorHom` sends `T 1 ⊗ 1` to `localizedLambda`. -/
theorem laurentTensorHom_lambda (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    laurentTensorHom F (LaurentPolynomial.T 1 ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
      localizedLambda F := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  rw [laurentTensorHom_tmul, laurentLambdaHom_T_one, map_one, mul_one]

/-- `laurentTensorHom` sends `1 ⊗ b` to `embedOrdinaryToLocalized b`. -/
theorem laurentTensorHom_ordinary (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ b : OrdinaryCohomologyRing F ℂ,
      laurentTensorHom F ((1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ] b) =
        embedOrdinaryToLocalized F b := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro b
  rw [laurentTensorHom_tmul, map_one, one_mul]

/-- The image of `λ⁻¹` under the canonical homomorphism is the inverse unit of
`localizedLambda`. -/
theorem laurentTensorHom_T_neg_one (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) =
      (((isUnit_localizedLambda F).unit⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
        LocalizedBorelLoopCohomology F ℂ) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  let u : (LocalizedBorelLoopCohomology F ℂ)ˣ := (isUnit_localizedLambda F).unit
  have hu : (u : LocalizedBorelLoopCohomology F ℂ) = localizedLambda F :=
    (isUnit_localizedLambda F).unit_spec
  have hprod : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, LaurentPolynomial.T_zero]
  have hX : ((LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
        (1 : OrdinaryCohomologyRing F ℂ)) *
      ((LaurentPolynomial.T 1 : LaurentPolynomial ℂ) ⊗ₜ[ℂ]
        (1 : OrdinaryCohomologyRing F ℂ)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hprod, mul_one]
    exact (Algebra.TensorProduct.one_def (R := ℂ) (A := LaurentPolynomial ℂ)
      (B := OrdinaryCohomologyRing F ℂ)).symm
  have hmul : laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ]
      (1 : OrdinaryCohomologyRing F ℂ)) * localizedLambda F = 1 := by
    rw [← laurentTensorHom_lambda F, ← map_mul, hX, map_one]
  have hmulu : laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ]
      (1 : OrdinaryCohomologyRing F ℂ)) * (u : LocalizedBorelLoopCohomology F ℂ) = 1 := by
    rw [hu, hmul]
  calc laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ))
      = laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) *
          1 := (mul_one _).symm
    _ = laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) *
          ((u : LocalizedBorelLoopCohomology F ℂ) * (u⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ)) := by
            rw [Units.mul_inv]
    _ = (laurentTensorHom F (LaurentPolynomial.T (-1) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) *
          (u : LocalizedBorelLoopCohomology F ℂ)) *
          (u⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ) := by rw [mul_assoc]
    _ = (u⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ) := by
            rw [hmulu, one_mul]

/-- The canonical homomorphism sends `T (n : ℤ)` to the `n`-th power of the equivariant
parameter unit. -/
theorem laurentTensorHom_T_nat (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (n : ℕ) (b : OrdinaryCohomologyRing F ℂ),
      laurentTensorHom F (LaurentPolynomial.T (n : ℤ) ⊗ₜ[ℂ] b) =
        (((isUnit_localizedLambda F).unit ^ n : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
          LocalizedBorelLoopCohomology F ℂ) * embedOrdinaryToLocalized F b := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro n b
  rw [laurentTensorHom_tmul]
  have hpow : (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial ℂ) =
      (LaurentPolynomial.T 1) ^ n := by
    rw [LaurentPolynomial.T_pow]
    congr 1
    ring
  rw [hpow, map_pow, laurentLambdaHom_T_one]
  let u : (LocalizedBorelLoopCohomology F ℂ)ˣ := (isUnit_localizedLambda F).unit
  have hu : (u : LocalizedBorelLoopCohomology F ℂ) = localizedLambda F :=
    (isUnit_localizedLambda F).unit_spec
  change (localizedLambda F) ^ n * embedOrdinaryToLocalized F b =
    ((u ^ n : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
      LocalizedBorelLoopCohomology F ℂ) * embedOrdinaryToLocalized F b
  have hpowu : (localizedLambda F) ^ n =
      ((u ^ n : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
        LocalizedBorelLoopCohomology F ℂ) := by
    rw [← hu]
    rw [Units.val_pow_eq_pow_val]
  rw [hpowu]

/-- The canonical homomorphism sends `T (-(n : ℤ))` to the `n`-th power of the inverse of the
equivariant parameter unit. -/
theorem laurentTensorHom_T_neg (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (n : ℕ) (b : OrdinaryCohomologyRing F ℂ),
      laurentTensorHom F (LaurentPolynomial.T (-(n : ℤ)) ⊗ₜ[ℂ] b) =
        ((((isUnit_localizedLambda F).unit⁻¹) ^ n :
            (LocalizedBorelLoopCohomology F ℂ)ˣ) :
          LocalizedBorelLoopCohomology F ℂ) * embedOrdinaryToLocalized F b := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro n b
  rw [laurentTensorHom_tmul]
  have hpow : (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial ℂ) =
      (LaurentPolynomial.T (-1)) ^ n := by
    rw [LaurentPolynomial.T_pow]
    congr 1
    ring
  rw [hpow, map_pow]
  have hTneg : laurentLambdaHom F (LaurentPolynomial.T (-1)) =
      (((isUnit_localizedLambda F).unit⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
        LocalizedBorelLoopCohomology F ℂ) := by
    have h := laurentTensorHom_T_neg_one F
    rw [laurentTensorHom_tmul, map_one, mul_one] at h
    exact h
  let u : (LocalizedBorelLoopCohomology F ℂ)ˣ := (isUnit_localizedLambda F).unit
  rw [show laurentLambdaHom F (LaurentPolynomial.T (-1)) =
      (((u⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
        LocalizedBorelLoopCohomology F ℂ)) from hTneg]
  change (((u⁻¹ : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
        LocalizedBorelLoopCohomology F ℂ) ^ n) * embedOrdinaryToLocalized F b =
      ((((u⁻¹) ^ n : (LocalizedBorelLoopCohomology F ℂ)ˣ) :
        LocalizedBorelLoopCohomology F ℂ)) * embedOrdinaryToLocalized F b
  rw [Units.val_pow_eq_pow_val]

/-- `IsLocalizedLaurentClass F x a` holds if and only if the canonical homomorphism sends `x`
to `a`. -/
theorem isLocalizedLaurentClass_iff_eq (F : Type) [TopologicalSpace F]
    (x : LaurentPolynomial ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ a : LocalizedBorelLoopCohomology F ℂ,
      IsLocalizedLaurentClass F x a ↔ laurentTensorHom F x = a := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro a
  rw [isLocalizedLaurentClass_def]
  constructor
  · rintro ⟨h, hlam, hord, hx⟩
    have hheq : h = laurentTensorHom F :=
      laurentTensor_algHom_ext F h (laurentTensorHom F) hlam
        (laurentTensorHom_lambda F) hord (laurentTensorHom_ordinary F)
    rw [← hx, hheq]
  · intro hx
    exact ⟨laurentTensorHom F, laurentTensorHom_lambda F,
      laurentTensorHom_ordinary F, hx⟩

end HodgeAtoms
