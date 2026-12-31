module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.chern_add
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.coefficient_homogeneous
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.models
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.point_model
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The coordinate characters give a rational basis of the character space. -/
theorem exists_characterBasis (r : ℕ) :
    ∃ b : Module.Basis (Fin r) ℚ
      (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))),
      ∀ j, b j = (1 : ℚ) ⊗ₜ[ℤ]
        (show Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) from
          Finsupp.single (ULift.up j) (1 : ℤ)) := by
  refine ⟨((Finsupp.basisSingleOne : Module.Basis (ULift.{u} (Fin r)) ℤ
    (ULift.{u} (Fin r) →₀ ℤ)).reindex Equiv.ulift).baseChange ℚ, fun j => ?_⟩
  erw [Module.Basis.baseChange_apply, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne]; rfl

/-- A bijective algebra map gives an algebra equivalence with the same values. -/
theorem exists_algEquiv_of_bijective {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (h : Function.Bijective φ) :
    ∃ e : A ≃ₐ[R] B, ∀ a, e a = φ a :=
  ⟨AlgEquiv.ofBijective φ h, fun _ => rfl⟩

/-- The coefficient homomorphism sends a character to its first Chern class. -/
theorem equivariantChowCoefficientHom_gen_val
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    (equivariantChowCoefficientHom (k := k) (r := r)
      (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ))).val =
      (equivariantChowChernClass (equivariantChowPoint (k := k) r) (stackFiniteLocallyFree_pullback
        (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1).val :=
  (congrArg Subtype.val (equivariantChowCoefficientHom_gen (k := k) (r := r) χ)).trans
    (equivariantChowHomogeneousOperation_coe _ _ _)

/-- Detection on the fundamental class makes the coefficient homomorphism bijective. -/
theorem equivariantChowCoefficientHom_bijective_of_detection
    (hdet : ∀ p : ℤ, ∀ c : EquivariantOperationalChowClass (equivariantChowPoint (k := k) r) p,
      equivariantChowOperatorAt c.val (equivariantChowPoint (k := k) r) (𝟙 _)
        (inc[(equivariantChowPoint (k := k) r), 0]
          (equivariantChowFundamentalClass (equivariantChowPoint (k := k) r) 0
            (equivariantChowPoint_nonempty k r))) = 0 → c = 0) :
    Function.Bijective (equivariantChowCoefficientHom (k := k) (r := r)) := by
  obtain ⟨b, hb⟩ := exists_characterBasis.{u} r
  refine equivariantChow_bijective_of_projective_models _ b
    (equivariantChowCoefficientHom (k := k) (r := r)) _
    (equivariantChowCoefficientHom_homogeneous (k := k) (r := r)) hdet (fun p => ?_)
  have model := equivariantChowPoint_projective_model p k r
  simp only [← hb] at model
  exact model

/-- A bijective coefficient homomorphism gives the comparison with its values on characters. -/
theorem exists_coefficient_equiv_of_bijective
    (hφ : Function.Bijective (equivariantChowCoefficientHom (k := k) (r := r))) :
    ∃ e : SymmetricAlgebra ℚ
        (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ≃ₐ[ℚ]
          equivariantOperationalChowRing (equivariantChowPoint (k := k) r),
      ∀ v, e (SymmetricAlgebra.ι ℚ _ v) =
        equivariantChowCoefficientHom (k := k) (r := r) (SymmetricAlgebra.ι ℚ _ v) := by
  obtain ⟨e, he⟩ := exists_algEquiv_of_bijective _ hφ
  exact ⟨e, fun v => he _⟩

/-- A bijective coefficient homomorphism gives an equivalence whose value on a character is
its first Chern class. -/
theorem exists_coefficient_equiv_chern_of_bijective
    (hφ : Function.Bijective (equivariantChowCoefficientHom (k := k) (r := r))) :
    ∃ e : SymmetricAlgebra ℚ
        (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ≃ₐ[ℚ]
          equivariantOperationalChowRing (equivariantChowPoint (k := k) r),
      ∀ χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))),
        (e (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ))).val =
          (equivariantChowChernClass (equivariantChowPoint (k := k) r) (stackFiniteLocallyFree_pullback
        (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
          (equivariantChowPoint (k := k) r).action).left
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1).val := by
  obtain ⟨e, he⟩ := exists_coefficient_equiv_of_bijective (k := k) (r := r) hφ
  have key : ∀ χ, _ := fun χ => equivariantChowCoefficientHom_gen_val (k := k) (r := r) χ
  simp only [← he] at key
  exact ⟨e, key⟩

/-- Detection on the fundamental class suffices for the split torus
coefficient comparison, including its value on every character. -/
theorem equivariantChowPoint_coefficients_of_detection
    (hdet : ∀ p : ℤ, ∀ c : EquivariantOperationalChowClass (equivariantChowPoint (k := k) r) p,
      equivariantChowOperatorAt c.val (equivariantChowPoint (k := k) r) (𝟙 _)
        (inc[(equivariantChowPoint (k := k) r), 0]
          (equivariantChowFundamentalClass (equivariantChowPoint (k := k) r) 0
            (equivariantChowPoint_nonempty k r))) = 0 → c = 0) :
    ∃ e : SymmetricAlgebra ℚ
        (ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) ≃ₐ[ℚ]
          equivariantOperationalChowRing (equivariantChowPoint (k := k) r),
      ∀ χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))),
        (e (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] χ))).val =
          (equivariantChowChernClass (equivariantChowPoint (k := k) r) (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget _ (equivariantChowPoint (k := k) r).stack
              (equivariantChowPoint (k := k) r).action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1).val :=
  exists_coefficient_equiv_chern_of_bijective
    (equivariantChowCoefficientHom_bijective_of_detection hdet)

end HodgeAtoms.Stack
