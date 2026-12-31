module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Yoneda
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Basic

public section
open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- If a representable functor `F` on schemes over `S` has a representing object `H` whose
structure morphism is proper, then the chosen representing object `F.reprX` is proper over `S`
as well, since it is isomorphic to `H` over `S`. -/
theorem isProper_reprX_of_isProper_representableBy {S : Scheme.{u}}
    (F : (Over S)ᵒᵖ ⥤ Type u) [F.IsRepresentable] {H : Over S}
    (e : F.RepresentableBy H) (hH : IsProper H.hom) : IsProper F.reprX.hom := by
  let φ : H ≅ F.reprX := e.isoReprX
  have hφ : φ.hom.left ≫ F.reprX.hom = H.hom := Over.w φ.hom
  let ψ : H.left ≅ F.reprX.left := (Over.forget S).mapIso φ
  have hψ : ψ.hom = φ.hom.left := rfl
  have hEq : F.reprX.hom = ψ.inv ≫ H.hom := by
    rw [← hφ, ← hψ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hEq]
  exact inferInstance

/-- A proper morphism of schemes is locally of finite type and quasi-compact. -/
theorem locallyOfFiniteType_and_quasiCompact_of_isProper {X S : Scheme.{u}} {f : X ⟶ S}
    (h : IsProper f) : LocallyOfFiniteType f ∧ QuasiCompact f := by
  have : UniversallyClosed f := h.toUniversallyClosed
  exact ⟨h.toLocallyOfFiniteType, inferInstance⟩

end HodgeAtoms.BihomogeneousHilbert
