module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBaseRestrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

/-! # The presheaf of isomorphism classes of `A ×_C h_T` is an algebraic space representing it -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
  {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
  [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
    (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))]

/-- The presheaf of isomorphism classes of the fibres of `A ×_C h_T`. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.comp_classes"]
abbrev compClasses : SchemePresheaf.{u} :=
  isoClassPresheaf (fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (fun v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t v) (fun b => twoFibreProductMapId.{u, u + 1} (f.vcomp g) t b)
    (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} (f.vcomp g) t v w (v ≫ w) rfl)

/-- The class in `compClasses` of an object of a fibre of `A ×_C h_T`. -/
abbrev compClass {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (compClasses f g t).obj b :=
  isoClass (D := fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (fun v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t v) (fun b => twoFibreProductMapId.{u, u + 1} (f.vcomp g) t b)
    (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} (f.vcomp g) t v w (v ≫ w) rfl) c

variable {f g t}


/-- The map on points from the classes of `A ×_C h_T` to the space representing `B ×_C h_T`. -/
def compClassPoint (R : SpaceRep g t) (b : Scheme.{u}ᵒᵖ) (x : (compClasses f g t).obj b) :
    R.space.obj b :=
  Quotient.lift (fun c => R.pointOf ((compFibreToBase f g t b).obj c))
    (fun c d h => (R.pointOf_eq_iff).2
      ⟨(compFibreToBase f g t b).mapIso (Classical.choice (show Nonempty (c ≅ d) from h))⟩)
    ((equivShrink _).symm x)

theorem compClassPoint_compClass (R : SpaceRep g t) {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    compClassPoint R b (compClass f g t c) = R.pointOf ((compFibreToBase f g t b).obj c) := by
  unfold compClassPoint compClass isoClass
  erw [Equiv.symm_apply_apply]
  rfl

/-- The morphism of presheaves from the classes of `A ×_C h_T` to the space of `B ×_C h_T`. -/
def compClassesToSpace (R : SpaceRep g t) : compClasses f g t ⟶ R.space where
  app b := TypeCat.ofHom (compClassPoint R b)
  naturality b b' v := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨c, rfl⟩ := exists_isoClass_eq _ _ _ x
    change compClassPoint R b' ((compClasses f g t).map v (compClass f g t c)) =
      R.space.map v (compClassPoint R b (compClass f g t c))
    rw [map_isoClass, compClassPoint_compClass, compClassPoint_compClass, ← R.pointOf_restrict]
    exact (R.pointOf_eq_iff).2 ⟨compFibreToBaseRestrict.{u, u + 1} f g t v c⟩


end HodgeAtoms.Stack
