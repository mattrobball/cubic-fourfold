module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.Field.IsField

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- A nonempty projective bundle over the spectrum of a field is irreducible. -/
theorem projectiveBundle_irreducible_over_field (K : Type u) [Field K]
    (F : (Spec (.of K)).Modules) [F.IsQuasicoherent]
    [Nonempty (projectiveBundle _ F)] : IrreducibleSpace (projectiveBundle _ F) := by
  let S := Spec (.of K)
  let R := Γ(S, ⊤)
  let e : R ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  have hR : IsField R := by
    refine ⟨⟨0, 1, fun h => zero_ne_one (α := K) ?_⟩, mul_comm, ?_⟩
    · simpa only [map_zero, map_one] using congrArg e h
    · intro x hx
      have hn : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
      refine ⟨e.symm (e x)⁻¹, e.injective ?_⟩
      rw [map_mul, RingEquiv.apply_symm_apply, mul_inv_cancel₀ hn, map_one]
  letI : Field R := hR.toField
  let A := TauCeti.SymmetricAlgebra.homogeneousSubmodule R
    ((Scheme.Modules.sectionsFunctor (X := S) ⊤).obj F)
  let Y := projectiveBundle S F
  let c : Y ≅ Proj A :=
    Y.topIso.symm ≪≫ projectiveBundle.projectionChartIso (E := F) (isAffineOpen_top S)
  have : Nonempty (Proj A) := Nonempty.map c.hom inferInstance
  exact c.hom.homeomorph.irreducibleSpace_iff.mpr
    (Stacks.AlgebraicGeometry.irreducibleSpace_proj_of_isDomain A)

end HodgeAtoms.Stack
