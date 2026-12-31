module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.borelLoopIsScalarTower
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology

import HodgeAtoms.Nodes.«def».iritani.scalar_extension_lift_bijective
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivial_borel_loop_base_change

public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms




/-- The canonical `ℂ[λ, z]_loc`-algebra homomorphism
`ℂ[λ, z]_loc ⊗_ℂ H^*(F; ℂ) → H^*_{T×ℂˣ}(F)_loc` for a trivial `ℂˣ`-action on `F`. -/
def trivialActionLocalizedHom (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    (HomogeneousParameterLocalization ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) →ₐ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology F ℂ :=
  Algebra.TensorProduct.lift
    (Algebra.ofId (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ))
    ((Algebra.TensorProduct.includeRight (R := MvPolynomial Bool ℂ)
        (A := HomogeneousParameterLocalization ℂ) (B := BorelLoopCohomologyRing F ℂ)).restrictScalars ℂ |>.comp
      ((Polynomial.CAlgHom (R := ℂ) (A := BorelCohomologyRing F ℂ)).comp
        (ordinaryToBorelCohomology F htriv)))
    (fun s a => by
      change (s ⊗ₜ[MvPolynomial Bool ℂ] (1 : BorelLoopCohomologyRing F ℂ)) *
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            Polynomial.C (ordinaryToBorelCohomology F htriv a)) =
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            Polynomial.C (ordinaryToBorelCohomology F htriv a)) *
          (s ⊗ₜ[MvPolynomial Bool ℂ] (1 : BorelLoopCohomologyRing F ℂ))
      simp [Algebra.TensorProduct.tmul_mul_tmul])

/-- Künneth identification `ℂ[λ, z]_loc ⊗_ℂ H^*(F; ℂ) ≃ H^*_{T×ℂˣ}(F)_loc` for a trivial
`ℂˣ`-action on `F`. -/
@[blueprint "borel_trivial_action_localized_equiv"]
theorem trivialActionLocalizedHom_bijective (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    Function.Bijective (trivialActionLocalizedHom F htriv) := by
  exact scalarExtensionLiftBijective (S := MvPolynomial Bool ℂ)
    (HomogeneousParameterLocalization ℂ)
    ((Polynomial.CAlgHom (R := ℂ) (A := BorelCohomologyRing F ℂ)).comp
      (ordinaryToBorelCohomology F htriv)) (trivialBorelLoopBaseChange F htriv)

/-- The `ℂ[λ, z]_loc`-algebra equivalence `ℂ[λ, z]_loc ⊗_ℂ H^*(F; ℂ) ≃ₐ H^*_{T×ℂˣ}(F)_loc` for a
trivial `ℂˣ`-action. -/
def trivialActionLocalizedEquiv (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    (HomogeneousParameterLocalization ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) ≃ₐ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology F ℂ :=
  AlgEquiv.ofBijective (trivialActionLocalizedHom F htriv)
    (trivialActionLocalizedHom_bijective F htriv)


/-- The equivariant parameter translation `λ ↦ λ - b z`, `z ↦ z` on `H^*_{T×ℂˣ}(F)_loc` for a
space `F` with trivial `ℂˣ`-action, fixing ordinary cohomology classes from `H^*(F; ℂ)`. -/
def localizedBorelTranslate (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (b : ℤ) :
    LocalizedBorelLoopCohomology F ℂ ≃ₐ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
  let e := (trivialActionLocalizedEquiv F htriv).restrictScalars ℂ
  e.symm.trans ((Algebra.TensorProduct.congr (homogeneousParameterTranslationAlgEquiv ℂ b)
    (AlgEquiv.refl (R := ℂ) (A₁ := OrdinaryCohomologyRing F ℂ))).trans e)

end HodgeAtoms
