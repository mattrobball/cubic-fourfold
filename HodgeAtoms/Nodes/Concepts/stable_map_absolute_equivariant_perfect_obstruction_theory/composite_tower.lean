module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.triangle.api

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u w
set_option backward.isDefEq.respectTransparency false

/-- A map represented by the first arrow of a short exact tower up to
isomorphisms becomes invertible when direct image kills the third term. -/
theorem towerDirectImage_first_isIso_of_isZero
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [(moduleDirectImage φ).Additive]
    {row : ShortComplex (CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ)}
    (h : row.ShortExact)
    {A B C' : DerivedCategory (SheafOfModules (ringCatSheaf S))}
    (ζ : A ⟶ DerivedCategory.Q.obj row.X₁) (l : DerivedCategory.Q.obj row.X₂ ≅ B)
    (r : DerivedCategory.Q.obj row.X₃ ⟶ C') (γ : A ⟶ B)
    (hζ : IsIso ζ) (hr : IsIso r) (hγ : ζ ≫ DerivedCategory.Q.map row.f ≫ l.hom = γ)
    (hz : Limits.IsZero ((unboundedTotalDirectImage φ).obj C')) :
    IsIso ((unboundedTotalDirectImage φ).map γ) := by
  let W := unboundedTotalDirectImage φ
  have h₃ : Limits.IsZero (W.obj (DerivedCategory.Q.obj row.X₃)) :=
    hz.of_iso (W.mapIso (asIso r))
  have h₁ : IsIso (W.map (DerivedCategory.Q.map row.f)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (towerDirectImage_distinguished φ h)).mp h₃
  change IsIso (W.map γ)
  rw [← hγ, Functor.map_comp, Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
