module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "CH" X:max => (equivariantChowTotalModule X : Type _)

namespace LocalizedEquivariantChow

/-- Pure tensors are additive in the localized coefficient. -/
theorem add_tmul (X : AffineEquivariantDMStack k r)
    (a b : Localization (equivariantChowDenominators.{u} r)) (x : CH X) :
    tmul X (a + b) x = tmul X a x + tmul X b x := by
  let _ := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.add_tmul a b x

/-- Scaling a pure tensor with a localized coefficient is multiplication in the coefficient. -/
theorem smul_tmul (X : AffineEquivariantDMStack k r)
    (a b : Localization (equivariantChowDenominators.{u} r)) (x : CH X) :
    a • tmul X b x = tmul X (a * b) x := by
  let _ := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  exact TensorProduct.smul_tmul' a b x

/-- A balanced additive map out of the tensor product of localized coefficients and total
Chow homology extends uniquely to an additive map on localized equivariant Chow homology. -/
theorem exists_addMonoidHom (X : AffineEquivariantDMStack k r) {P : Type*} [AddCommGroup P]
    (f : Localization (equivariantChowDenominators.{u} r) →+ CH X →+ P)
    (hf : ∀ (c : EquivariantChowCoefficients.{u} r)
      (a : Localization (equivariantChowDenominators.{u} r)) (x : CH X),
        f (algebraMap _ (Localization (equivariantChowDenominators.{u} r)) c * a) x =
          f a (equivariantOpCap X (equivariantChowCoefficientMap X c) x)) :
    ∃ F : LocalizedEquivariantChow X →+ P, ∀ a x, F (tmul X a x) = f a x := by
  let _ := Module.compHom (CH X)
    ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  have hf' : ∀ (c : EquivariantChowCoefficients.{u} r)
      (a : Localization (equivariantChowDenominators.{u} r)) (x : CH X),
        f (c • a) x = f a (c • x) := by
    intro c a x
    exact (congrArg (fun b => f b x) (Algebra.smul_def c a)).trans (hf c a x)
  exact ⟨TensorProduct.liftAddHom f hf', fun a x => TensorProduct.liftAddHom_tmul f hf' a x⟩

end LocalizedEquivariantChow

end HodgeAtoms.Stack
