module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structureSheaf
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Limits Opposite TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

section

variable {C : Type} [Category.{0} C]
  {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
  [(pullbackFunctor a).IsContinuous (topology Y) (topology X)]
  [RepresentablyFlat (pullbackFunctor a)]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The geometric morphism from the total étale topos of X to that of Y induced by the
continuous, representably flat levelwise base-change functor. -/
@[blueprint "HodgeAtoms.Stack.SimplicialSpaceEtaleSite.geometricMorphism"]
def geometricMorphism : GeometricMorphism (topology Y) (topology X) where
  L := Functor.sheafPullbackConstruction.sheafPullback (pullbackFunctor a)
    (Type (u + 1)) (topology Y) (topology X)
  R := (pullbackFunctor a).sheafPushforwardContinuous (Type (u + 1)) (topology Y) (topology X)
  adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (pullbackFunctor a)
    (Type (u + 1)) (topology Y) (topology X)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each étale object, the transported ring operations on the direct image are the
operations on sections over its base change. -/
@[no_expose]
def ringedDirectImageIsoGeneral (B : Sheaf (topology X) CommRingCat.{u + 1}) :
    Σ e : ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{u + 1}
      (topology Y) (topology X)).obj B ≅
        (CategoryTheory.Sheaf.ringedDirectImage (geometricMorphism a)).obj B,
      PLift (∀ (U : (SimplicialSpaceEtaleSite Y)ᵒᵖ)
        (x : B.obj.obj ((pullbackFunctor a).op.obj U)), (e.hom.hom.app U) x = x) := by
  let h := CategoryTheory.Sheaf.ringedDirectImage_precomposition
    (pullbackFunctor a) (geometricMorphism a) rfl
  refine ⟨(Classical.choose h).app B, ⟨?_⟩⟩
  have hB := Classical.choose_spec h B
  intro U x
  have hU := NatTrans.congr_app (congrArg InducedCategory.Hom.hom hB) U
  have hx := ConcreteCategory.congr_hom (CC := fun X ↦ X) hU x
  exact hx.trans (by rfl)

end

/-- The ringed-topos morphism induced by continuous, representably flat levelwise base change.
Its map on structure sheaves comes from pulling back functions along the levelwise
fibre-product projections. -/
@[blueprint "simplicial_space_etale_ringed_morphism"]
def ringedToposMorphism {C : Type} [Category.{0} C]
    {X Y : Cᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (ha : (pullbackFunctor a).IsContinuous (topology Y) (topology X) ∧
      RepresentablyFlat (pullbackFunctor a)) :
    Sheaf.RingedToposMorphism (structureSheaf Y) (structureSheaf X) := by
  letI := ha.1
  letI := ha.2
  let B := structureSheaf X
  let T := ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{u + 1}
    (topology Y) (topology X)).obj B
  let lift := commRingUniverseLift.{0, u + 1}
  have h : structurePresheaf Y ⋙ lift ⟶ T.obj :=
    Functor.whiskerRight (structurePresheafMap a) lift ≫
      Functor.whiskerLeft (pullbackFunctor a).op
        (toSheafify (topology X) (structurePresheaf X ⋙ lift))
  let hSheaf := ((sheafificationAdjunction (topology Y) CommRingCat.{u + 1}).homEquiv
    (structurePresheaf Y ⋙ lift) T).symm h
  exact {
    geometric := geometricMorphism a
    structureMap :=
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (geometricMorphism a)).homEquiv
        (structureSheaf Y) B).symm (hSheaf ≫ (ringedDirectImageIsoGeneral a B).1.hom) }


end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
