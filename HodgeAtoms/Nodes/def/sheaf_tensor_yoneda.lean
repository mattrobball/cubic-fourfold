module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.type_sheafification_preservesFiniteLimits

public section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

namespace HodgeAtoms

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C : Type w} [Category.{w} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]

/-- Comparison isomorphism identifying the sheafification of a tensor with a representable
against the tensor of the sheaf with the sheafified representable. -/
noncomputable def sheafTensorYonedaIso (X0 : C) (Z : Sheaf J (Type w)) :
    (presheafToSheaf J (Type w)).obj (Z.obj ⊗ yoneda.obj X0) ≅
      Z ⊗ (presheafToSheaf J (Type w)).obj (yoneda.obj X0) := by
  let L := presheafToSheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  letI : PreservesFiniteLimits L := inferInstance
  letI : L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts L
  let eδ : L.obj (Z.obj ⊗ yoneda.obj X0) ≅ L.obj Z.obj ⊗ L.obj (yoneda.obj X0) :=
    { hom := Functor.OplaxMonoidal.δ L Z.obj (yoneda.obj X0)
      inv := Functor.LaxMonoidal.μ L Z.obj (yoneda.obj X0)
      hom_inv_id := Functor.Monoidal.δ_μ L Z.obj (yoneda.obj X0)
      inv_hom_id := Functor.Monoidal.μ_δ L Z.obj (yoneda.obj X0) }
  exact eδ ≪≫ MonoidalCategory.whiskerRightIso (asIso (adj.counit.app Z)) (L.obj (yoneda.obj X0))

lemma sheafTensorYonedaIso_hom_unit (X0 : C) (Z : Sheaf J (Type w))
    (U : Cᵒᵖ) (z : Z.obj.obj U) (h : U.unop ⟶ X0) :
    let adj := sheafificationAdjunction J (Type w)
    (sheafTensorYonedaIso (J := J) X0 Z).hom.hom.app U
      ((adj.unit.app (Z.obj ⊗ yoneda.obj X0)).app U (z, h)) =
      (z, (adj.unit.app (yoneda.obj X0)).app U h) := by
  let L := presheafToSheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  let : PreservesFiniteLimits L := inferInstance
  let : L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts L
  have hfst : adj.unit.app (Z.obj ⊗ yoneda.obj X0) ≫
      (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫ (fst Z (L.obj (yoneda.obj X0))).hom =
      fst Z.obj (yoneda.obj X0) := by
    have h1 : (sheafTensorYonedaIso (J := J) X0 Z).hom ≫ fst Z (L.obj (yoneda.obj X0)) =
        L.map (fst Z.obj (yoneda.obj X0)) ≫ adj.counit.app Z := by
      dsimp only [sheafTensorYonedaIso]
      rw [Iso.trans_hom, Category.assoc, MonoidalCategory.whiskerRightIso_hom,
        CartesianMonoidalCategory.whiskerRight_fst]
      dsimp only
      have hδ : Functor.OplaxMonoidal.δ L Z.obj (yoneda.obj X0) ≫
          fst (L.obj Z.obj) (L.obj (yoneda.obj X0)) = L.map (fst Z.obj (yoneda.obj X0)) := by
        simp
      erw [reassoc_of% hδ]
    have h1' : (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫ (fst Z (L.obj (yoneda.obj X0))).hom =
        (L.map (fst Z.obj (yoneda.obj X0))).hom ≫ (adj.counit.app Z).hom :=
      congrArg InducedCategory.Hom.hom h1
    rw [h1', ← Category.assoc]
    have hnat := adj.unit.naturality (fst Z.obj (yoneda.obj X0))
    change (adj.unit.app (Z.obj ⊗ yoneda.obj X0) ≫
      (presheafToSheaf J (Type w) ⋙ sheafToPresheaf J (Type w)).map (fst Z.obj (yoneda.obj X0))) ≫
      (sheafToPresheaf J (Type w)).map (adj.counit.app Z) = _
    rw [← hnat, Category.assoc]
    have htri := adj.right_triangle_components Z
    change fst Z.obj (yoneda.obj X0) ≫ adj.unit.app ((sheafToPresheaf J (Type w)).obj Z) ≫
      (sheafToPresheaf J (Type w)).map (adj.counit.app Z) = _
    rw [htri]
    exact Category.comp_id _
  have hsnd : adj.unit.app (Z.obj ⊗ yoneda.obj X0) ≫
      (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫ (snd Z (L.obj (yoneda.obj X0))).hom =
      snd Z.obj (yoneda.obj X0) ≫ adj.unit.app (yoneda.obj X0) := by
    have h1 : (sheafTensorYonedaIso (J := J) X0 Z).hom ≫ snd Z (L.obj (yoneda.obj X0)) =
        L.map (snd Z.obj (yoneda.obj X0)) := by
      dsimp only [sheafTensorYonedaIso]
      rw [Iso.trans_hom, Category.assoc, MonoidalCategory.whiskerRightIso_hom]
      dsimp only
      erw [CartesianMonoidalCategory.whiskerRight_snd]
      change Functor.OplaxMonoidal.δ L Z.obj (yoneda.obj X0) ≫
          snd (L.obj Z.obj) (L.obj (yoneda.obj X0)) = L.map (snd Z.obj (yoneda.obj X0))
      simp
    have h1' : (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫ (snd Z (L.obj (yoneda.obj X0))).hom =
        (L.map (snd Z.obj (yoneda.obj X0))).hom :=
      congrArg InducedCategory.Hom.hom h1
    rw [h1']
    exact (adj.unit.naturality (snd Z.obj (yoneda.obj X0))).symm
  apply Prod.ext
  · exact congrArg (fun η => η.app U (z, h)) hfst
  · exact congrArg (fun η => η.app U (z, h)) hsnd

lemma sheafTensorYonedaIso_snd (X0 : C) (Z : Sheaf J (Type w)) :
    (sheafTensorYonedaIso (J := J) X0 Z).hom ≫
        CartesianMonoidalCategory.snd Z ((presheafToSheaf J (Type w)).obj (yoneda.obj X0)) =
      (presheafToSheaf J (Type w)).map (CartesianMonoidalCategory.snd Z.obj (yoneda.obj X0)) := by
  let L := presheafToSheaf J (Type w)
  let adj := sheafificationAdjunction J (Type w)
  let : PreservesFiniteLimits L := inferInstance
  let : L.Monoidal := Functor.Monoidal.ofChosenFiniteProducts L
  dsimp only [sheafTensorYonedaIso]
  rw [Iso.trans_hom, Category.assoc, MonoidalCategory.whiskerRightIso_hom]
  dsimp only
  erw [CartesianMonoidalCategory.whiskerRight_snd]
  change Functor.OplaxMonoidal.δ L Z.obj (yoneda.obj X0) ≫
      CartesianMonoidalCategory.snd (L.obj Z.obj) (L.obj (yoneda.obj X0)) =
    L.map (CartesianMonoidalCategory.snd Z.obj (yoneda.obj X0))
  simp

/-- Lift a presheaf morphism out of `Z.obj ⊗ yoneda.obj X0` to a sheaf morphism out of
`Z ⊗ (presheafToSheaf J _).obj (yoneda.obj X0)` via `sheafTensorYonedaIso` and the
sheafification adjunction. -/
noncomputable def liftTensorYoneda (X0 : C) {Z Y : Sheaf J (Type w)}
    (u : Z.obj ⊗ yoneda.obj X0 ⟶ Y.obj) :
    Z ⊗ (presheafToSheaf J (Type w)).obj (yoneda.obj X0) ⟶ Y :=
  (sheafTensorYonedaIso (J := J) X0 Z).inv ≫
    ((sheafificationAdjunction J (Type w)).homEquiv (Z.obj ⊗ yoneda.obj X0) Y).symm u

lemma liftTensorYoneda_apply (X0 : C) {Z Y : Sheaf J (Type w)}
    (u : Z.obj ⊗ yoneda.obj X0 ⟶ Y.obj) (U : Cᵒᵖ) (z : Z.obj.obj U) (h : U.unop ⟶ X0) :
    (liftTensorYoneda (J := J) X0 u).hom.app U
      (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X0)).app U h) =
      u.app U (z, h) := by
  let adj := sheafificationAdjunction J (Type w)
  rw [← sheafTensorYonedaIso_hom_unit (J := J) X0 Z U z h]
  have hcomp : adj.unit.app (Z.obj ⊗ yoneda.obj X0) ≫
      (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫ (liftTensorYoneda (J := J) X0 u).hom = u := by
    have hinv : (sheafTensorYonedaIso (J := J) X0 Z).hom ≫
        (sheafTensorYonedaIso (J := J) X0 Z).inv = 𝟙 _ := Iso.hom_inv_id _
    have hinv' : (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫
        (sheafTensorYonedaIso (J := J) X0 Z).inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom hinv
    change adj.unit.app (Z.obj ⊗ yoneda.obj X0) ≫
      (sheafTensorYonedaIso (J := J) X0 Z).hom.hom ≫
      (sheafTensorYonedaIso (J := J) X0 Z).inv.hom ≫
      ((adj.homEquiv (Z.obj ⊗ yoneda.obj X0) Y).symm u).hom = u
    rw [reassoc_of% hinv']
    exact (adj.homEquiv (Z.obj ⊗ yoneda.obj X0) Y).apply_symm_apply u
  exact congrArg (fun η => η.app U (z, h)) hcomp

lemma ext_tensor_yoneda (X0 : C) {Z Y : Sheaf J (Type w)}
    {a b : Z ⊗ (presheafToSheaf J (Type w)).obj (yoneda.obj X0) ⟶ Y}
    (hab : ∀ (U : Cᵒᵖ) (z : Z.obj.obj U) (h : U.unop ⟶ X0),
      a.hom.app U (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X0)).app U h) =
      b.hom.app U (z, ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X0)).app U h)) :
    a = b := by
  let adj := sheafificationAdjunction J (Type w)
  apply (cancel_epi (sheafTensorYonedaIso (J := J) X0 Z).hom).mp
  apply (adj.homEquiv (Z.obj ⊗ yoneda.obj X0) Y).injective
  ext U ⟨z, h⟩
  have h1 := sheafTensorYonedaIso_hom_unit (J := J) X0 Z U z h
  change a.hom.app U ((sheafTensorYonedaIso (J := J) X0 Z).hom.hom.app U
      ((adj.unit.app (Z.obj ⊗ yoneda.obj X0)).app U (z, h))) =
    b.hom.app U ((sheafTensorYonedaIso (J := J) X0 Z).hom.hom.app U
      ((adj.unit.app (Z.obj ⊗ yoneda.obj X0)).app U (z, h)))
  rw [h1]
  exact hab U z h

end HodgeAtoms
