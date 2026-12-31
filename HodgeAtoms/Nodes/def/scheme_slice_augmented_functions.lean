module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

universe u

/-- The augmented algebra of functions on a pointed scheme over `T`, evaluated after every
base change `U ⟶ T`. The structure map pulls back along `Y ×[T] U ⟶ U`, and the augmentation
pulls back along the section induced by the point. -/
@[blueprint "scheme_slice_augmented_functions"]
def schemeSliceAugmentedFunctions {T : Scheme.{u}} (Y : Over T)
    (z : 𝟙_ (Over T) ⟶ Y) :
    Over (Under.mk (𝟙 ((Over.forget T).op ⋙ Scheme.Γ))) := by
  let P := prod.functor.obj Y
  let projection : P ⟶ 𝟭 (Over T) :=
    { app := fun _ => prod.snd
      naturality := by intro U W f; simp [P] }
  let sectionMap : 𝟭 (Over T) ⟶ P :=
    { app := fun U => prod.lift (CartesianMonoidalCategory.toUnit U ≫ z) (𝟙 U)
      naturality := by
        intro U W f
        apply prod.hom_ext <;> simp [P] }
  let u := Functor.whiskerRight
    (NatTrans.op (Functor.whiskerRight projection (Over.forget T))) Scheme.Γ
  let e := Functor.whiskerRight
    (NatTrans.op (Functor.whiskerRight sectionMap (Over.forget T))) Scheme.Γ
  refine Over.mk (Under.homMk (U := Under.mk u) (V := Under.mk (𝟙 _)) e ?_)
  apply NatTrans.ext
  funext U
  change Scheme.Γ.map _ ≫ Scheme.Γ.map _ = 𝟙 _
  rw [← Scheme.Γ.map_comp, ← Scheme.Γ.map_id]
  congr 1
  have h : sectionMap.app U.unop ≫ projection.app U.unop = 𝟙 U.unop :=
    prod.lift_snd _ _
  change ((Over.forget T).map (projection.app U.unop)).op ≫
    ((Over.forget T).map (sectionMap.app U.unop)).op = 𝟙 _
  rw [← op_comp, ← Functor.map_comp, h]
  rfl

/-- The underlying functor of `schemeSliceAugmentedFunctions Y z` at `op q` is global
functions on the product `Y ⨯ q` over `T`. -/
theorem schemeSliceAugmentedFunctions_left_right_obj {T : Scheme.{u}} (Y : Over T)
    (z : 𝟙_ (Over T) ⟶ Y) (q : Over T) :
    (schemeSliceAugmentedFunctions Y z).left.right.obj (Opposite.op q) =
      Scheme.Γ.obj (Opposite.op ((Y ⨯ q).left)) :=
  rfl

/-- The underlying functor of `schemeSliceAugmentedFunctions Y z` on morphisms is pullback
along `prod.map (𝟙 Y) f`. -/
theorem schemeSliceAugmentedFunctions_left_right_map {T : Scheme.{u}} (Y : Over T)
    (z : 𝟙_ (Over T) ⟶ Y) {q q' : Over T} (f : q ⟶ q') :
    (schemeSliceAugmentedFunctions Y z).left.right.map f.op =
      Scheme.Γ.map ((Over.forget T).map (prod.map (𝟙 Y) f)).op :=
  rfl

/-- The structure map of `schemeSliceAugmentedFunctions Y z` at `op q` is pullback along
`prod.snd`. -/
theorem schemeSliceAugmentedFunctions_left_hom_app {T : Scheme.{u}} (Y : Over T)
    (z : 𝟙_ (Over T) ⟶ Y) (q : Over T) :
    (schemeSliceAugmentedFunctions Y z).left.hom.app (Opposite.op q) =
      Scheme.Γ.map ((Over.forget T).map (prod.snd : Y ⨯ q ⟶ q)).op :=
  rfl

/-- The augmentation of `schemeSliceAugmentedFunctions Y z` at `op q` is pullback along the
section `prod.lift (toUnit q ≫ z) (𝟙 q)`. -/
theorem schemeSliceAugmentedFunctions_hom_right_app {T : Scheme.{u}} (Y : Over T)
    (z : 𝟙_ (Over T) ⟶ Y) (q : Over T) :
    (schemeSliceAugmentedFunctions Y z).hom.right.app (Opposite.op q) =
      Scheme.Γ.map ((Over.forget T).map
        (prod.lift (CartesianMonoidalCategory.toUnit q ≫ z) (𝟙 q))).op :=
  rfl

end HodgeAtoms
