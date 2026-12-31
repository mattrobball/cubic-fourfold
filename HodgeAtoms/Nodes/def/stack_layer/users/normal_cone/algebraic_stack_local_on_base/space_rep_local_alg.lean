module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_local_small
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Limits

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The presheaf of isomorphism classes in the fibres of a 2-fibre product represented by
an algebraic space is itself an algebraic space. -/
@[blueprint "space_rep_local_alg"]
theorem space_rep_local_alg {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    (R : SpaceRep f t) :
    letI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
      fun b => space_rep_local_small f t R b
    IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) := by
  classical
  letI SM : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    fun b => space_rep_local_small f t R b
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {_b _b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} f t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w :=
    fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl
  -- The representing space and the presheaf of isomorphism classes are isomorphic
  -- as presheaves on schemes: on fibres, both are the set of objects modulo isomorphism,
  -- and the representing space's equivalence identifies the two.
  let hcomponent : ∀ b : Scheme.{u}ᵒᵖ,
      R.space.obj b ≅ (isoClassPresheaf D M mId mComp).obj b := by
    intro b
    refine
      { hom := TypeCat.ofHom fun x => isoClass M mId mComp (R.objOf x)
        inv := TypeCat.ofHom fun y =>
          R.pointOf (Classical.choose (exists_isoClass_eq M mId mComp y))
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · apply ConcreteCategory.hom_ext
      intro x
      show R.pointOf (Classical.choose (exists_isoClass_eq M mId mComp
          (isoClass M mId mComp (R.objOf x)))) = x
      exact ((R.pointOf_eq_iff).2
          ⟨Classical.choice ((isoClass_eq_iff M mId mComp).mp
            (Classical.choose_spec (exists_isoClass_eq M mId mComp
              (isoClass M mId mComp (R.objOf x)))))⟩).trans (R.pointOf_objOf x)
    · apply ConcreteCategory.hom_ext
      intro y
      obtain ⟨c, hc⟩ := exists_isoClass_eq M mId mComp y
      subst hc
      show isoClass M mId mComp
          (R.objOf (R.pointOf (Classical.choose (exists_isoClass_eq M mId mComp
            (isoClass M mId mComp c))))) = isoClass M mId mComp c
      have hp : R.pointOf (Classical.choose (exists_isoClass_eq M mId mComp
          (isoClass M mId mComp c))) = R.pointOf c :=
        (R.pointOf_eq_iff).2
          ⟨Classical.choice ((isoClass_eq_iff M mId mComp).mp
            (Classical.choose_spec (exists_isoClass_eq M mId mComp
              (isoClass M mId mComp c))))⟩
      rw [hp]
      exact (isoClass_eq_iff M mId mComp).2
        ⟨Classical.choice ((R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf c)))⟩
  have hnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      R.space.map v ≫ (hcomponent b').hom =
        (hcomponent b).hom ≫ (isoClassPresheaf D M mId mComp).map v := by
    intro b b' v
    apply ConcreteCategory.hom_ext
    intro x
    change (hcomponent b').hom (R.space.map v x) =
      (isoClassPresheaf D M mId mComp).map v ((hcomponent b).hom x)
    change isoClass M mId mComp (R.objOf (R.space.map v x)) =
      (isoClassPresheaf D M mId mComp).map v (isoClass M mId mComp (R.objOf x))
    rw [map_isoClass M mId mComp v (R.objOf x)]
    exact (isoClass_eq_iff M mId mComp).2
      ⟨(R.naturality v).app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)⟩
  have e : R.space ≅ isoClassPresheaf D M mId mComp :=
    NatIso.ofComponents hcomponent hnat
  exact IsAlgebraicSpace.of_iso e R.isAlgebraicSpace

end HodgeAtoms.Stack
