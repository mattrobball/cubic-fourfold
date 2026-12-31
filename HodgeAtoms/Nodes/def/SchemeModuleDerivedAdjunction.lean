module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.absolute_right_derived_of_k_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import TauCeti.Algebra.Homology.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local notation "W" => HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)
local notation "F" => Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ)
local notation "G" => Functor.mapHomologicalComplex (pushforward f) (ComplexShape.up ℤ)

/-- K-injective replacements give an absolute right derivation of scheme pushforward. -/
theorem hasRightDerivedPushforward :
    ∃ h : (G ⋙ DerivedCategory.Q (C := Y.Modules)).HasRightDerivedFunctor W,
      letI := h
      let R := (G ⋙ DerivedCategory.Q (C := Y.Modules)).totalRightDerived (DerivedCategory.Q (C := X.Modules)) W
      let β := (G ⋙ DerivedCategory.Q (C := Y.Modules)).totalRightDerivedUnit (DerivedCategory.Q (C := X.Modules)) W
      ∀ T : DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules,
        (R ⋙ T).IsRightDerivedFunctor
          (Functor.whiskerRight β T ≫ (Functor.associator _ _ _).hom) W :=
  HodgeAtoms.absoluteRightDerivedOfKInjective (pushforward f)
    (fun K => unbounded_k_injective_replacement _ _ X.ringCatSheaf K)

/- The absolute left derivation supplies the existence instance locally where Mathlib's total
derived functor is used. The witness is already recorded by `scheme_module_pullback_derivation`. -/

/- The K-injective derivation supplies the existence instance locally where Mathlib's
total right derived functor is used. The witness is `hasRightDerivedPushforward`. -/



end AlgebraicGeometry.Scheme.Modules
