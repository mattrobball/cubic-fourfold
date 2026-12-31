module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Normalization.Finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.residue_field_sections_ess_finite_type

/-!
# The normalization of a point closure of a scheme of finite type over a field is finite

For a scheme `X` locally of finite type over a field `K` and a point `x` of `X`, the normalization
of `X` in the residue field `κ(x)` (the relative normalization of `Spec κ(x) ⟶ X`, that is, the
normalization of the integral closed subscheme `{x}‾`) is finite over `X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Let `K` be a field, `X` a scheme with a morphism `p : X ⟶ Spec K` locally of finite type, and
`x` a point of `X`. The relative normalization `ν : X̃ ⟶ X` of the canonical morphism
`Spec κ(x) ⟶ X` is a finite morphism. -/
@[blueprint "def.stack_layer.is_stable_map.normalization_point_finite"]
theorem isFinite_fromNormalization_fromSpecResidueField (K : Type u) [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (x : X) :
    IsFinite (X.fromSpecResidueField x).fromNormalization := by
  set f := X.fromSpecResidueField x
  refine f.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  let := (f.app U).hom.toAlgebra
  -- `Γ(X, U)` is of finite type over the field `K`, hence Nagata.
  have hNagata : TauCeti.Ring.IsNagata Γ(X, U) := by
    let φ : K →+* Γ(X, U) :=
      (p.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    let : Algebra K Γ(X, U) := φ.toAlgebra
    have : Algebra.FiniteType K Γ(X, U) := by
      rw [← RingHom.finiteType_algebraMap]
      exact RingHom.FiniteType.comp (p.finiteType_appLE (isAffineOpen_top _) hU le_top)
        (RingHom.FiniteType.of_surjective _
          (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.surjective)
    have := TauCeti.Ring.IsUniversallyJapanese.of_field K
    exact TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType K Γ(X, U)
  -- The sections of `Spec κ(x)` over `f ⁻¹ᵁ U` form a reduced ring, essentially of finite type
  -- over `Γ(X, U)`.
  have : IsReduced Γ(Spec (X.residueField x), f ⁻¹ᵁ U) := inferInstance
  have : Algebra.EssFiniteType Γ(X, U) Γ(Spec (X.residueField x), f ⁻¹ᵁ U) :=
    essFiniteType_app_fromSpecResidueField x hU
  exact TauCeti.Ring.IsNagata.finite_integralClosure _

end HodgeAtoms
