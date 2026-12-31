module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

public noncomputable section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v

/-- Transport of a colimit presentation across a colimit-preserving functor. Given objects
`P₁ P₂` in a category `A` with a map `δ : P₁ ⟶ P₂`, objects `Q₁ Q₂` in a category `B` with a
map `ε : Q₁ ⟶ Q₂`, a functor `F : A ⥤ B` preserving zero morphisms (that is, sending every
zero morphism to zero) and preserving the colimit of the parallelPair of `δ` and `0`, and
isomorphisms `e₁ : F.obj P₁ ≅ Q₁`, `e₂ : F.obj P₂ ≅ Q₂` intertwining `δ` and `ε`
(`F.map δ ≫ e₂.hom = e₁.hom ≫ ε`),
there is an isomorphism `F.obj (colimit (parallelPair δ 0)) ≅ colimit (parallelPair ε 0)` given
by composing the colimit-preservation isomorphism for `F` with the induced colimit isomorphism. -/
@[blueprint "HodgeAtoms.Stack.existsRestrict_cokernelTransport"]
theorem existsRestrict_cokernelTransport {A B : Type v} [Category A] [Category B]
    [HasZeroMorphisms A] [HasZeroMorphisms B]
    {P₁ P₂ : A} {δ : P₁ ⟶ P₂} {Q₁ Q₂ : B} {ε : Q₁ ⟶ Q₂}
    [HasColimit (parallelPair δ 0)] [HasColimit (parallelPair ε 0)]
    {F : A ⥤ B} [PreservesColimit (parallelPair δ 0) F] [F.PreservesZeroMorphisms]
    (e₁ : F.obj P₁ ≅ Q₁) (e₂ : F.obj P₂ ≅ Q₂) (hcomm : F.map δ ≫ e₂.hom = e₁.hom ≫ ε) :
    ∃ iso : F.obj (colimit (parallelPair δ 0)) ≅ colimit (parallelPair ε 0),
      iso.hom =
        (CategoryTheory.preservesColimitIso F (parallelPair δ 0)).hom ≫
          (HasColimit.isoOfNatIso (parallelPairIsoMk e₁ e₂ hcomm (by simp))).hom ∧
      iso.inv =
        (HasColimit.isoOfNatIso (parallelPairIsoMk e₁ e₂ hcomm (by simp))).inv ≫
          (CategoryTheory.preservesColimitIso F (parallelPair δ 0)).inv := by
  refine ⟨(CategoryTheory.preservesColimitIso F (parallelPair δ 0)) ≪≫
    HasColimit.isoOfNatIso (parallelPairIsoMk e₁ e₂ hcomm (by simp)), ?_, ?_⟩
  · simp
  · simp

/-- Naturality of the sheafification unit for presheaves of modules: the unit at `P` followed
by the sheafification of a map `f : P ⟶ Q` equals `f` followed by the unit at `Q`. -/
@[blueprint "HodgeAtoms.Stack.existsRestrict_sheafifyUnitNaturality"]
theorem existsRestrict_sheafifyUnitNaturality {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    {P Q : PresheafOfModules.{v} R.obj} (f : P ⟶ Q) :
    (PresheafOfModules.toSheafify (𝟙 R.obj) (CategoryTheory.toSheafify J P.presheaf)) ≫
        ((PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map f).val =
      f ≫ (PresheafOfModules.toSheafify (𝟙 R.obj) (CategoryTheory.toSheafify J Q.presheaf)) := by
  have hunit : ∀ P₀ : PresheafOfModules.{v} R.obj,
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P₀ =
        PresheafOfModules.toSheafify (𝟙 R.obj) (CategoryTheory.toSheafify J P₀.presheaf) := by
    intro P₀
    apply (PresheafOfModules.toPresheaf R.obj).map_injective
    simp only [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app,
      PresheafOfModules.toPresheaf_map_toSheafify]
    rfl
  rw [← hunit P, ← hunit Q]
  exact ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.naturality f).symm

/-- The triangle identity for the sheafification adjunction, elementwise: the counit of the
sheafification adjunction at a sheaf `G`, applied to the unit at the underlying presheaf of
`G`, is the identity. -/
@[blueprint "HodgeAtoms.Stack.existsRestrict_sheafifyTriangle"]
theorem existsRestrict_sheafifyTriangle {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v})
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (G : SheafOfModules.{v} R) {X : C} (y : G.val.obj (Opposite.op X)) :
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app G).val.app (Opposite.op X)
        ((PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J G.val.presheaf)).app (Opposite.op X) y) = y := by
  have hunit : ∀ P₀ : PresheafOfModules.{v} R.obj,
      (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P₀ =
        PresheafOfModules.toSheafify (𝟙 R.obj) (CategoryTheory.toSheafify J P₀.presheaf) := by
    intro P₀
    apply (PresheafOfModules.toPresheaf R.obj).map_injective
    simp only [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app,
      PresheafOfModules.toPresheaf_map_toSheafify]
    rfl
  calc ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app G).val.app (Opposite.op X)
        ((PresheafOfModules.toSheafify (𝟙 R.obj)
          (CategoryTheory.toSheafify J G.val.presheaf)).app (Opposite.op X) y)
      = ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app G).val.app (Opposite.op X)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app G.val).app (Opposite.op X) y) :=
      congrArg (fun k => ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app
          G).val.app (Opposite.op X) (k.app (Opposite.op X) y)) (hunit G.val).symm
    _ = y := congrArg (fun k => k.app (Opposite.op X) y)
        ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).right_triangle_components G)

end HodgeAtoms.Stack
