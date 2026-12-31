module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the fibre categories of a stack in groupoids are thin, its presheaf of isomorphism
classes is a sheaf of sets. -/
@[blueprint "iso_class_presheaf_two_fibre_product_isSheaf_of_thin"]
theorem iso_class_presheaf_two_fibre_product_isSheaf_of_thin
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))]
    (hthin : ∀ b : Scheme.{u}ᵒᵖ,
      ∀ (c d : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
        Subsingleton (c ⟶ d)) :
    Presieve.IsSheaf Scheme.fppfTopology (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) := by
  classical
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} f t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w := fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl
  let P : SchemePresheaf.{u} := isoClassPresheaf D M mId mComp
  let S : StackInGroupoids.{u} := twoFibreProductStack f t
  have hGroupoid : ∀ b : Scheme.{u}ᵒᵖ, IsGroupoid (D b) := fun b => S.isGroupoid b.unop
  have hex : ∀ (b : Scheme.{u}ᵒᵖ) (x : P.obj b), ∃ c : D b, isoClass M mId mComp c = x :=
    fun b x => exists_isoClass_eq M mId mComp x
  choose rep hrep using hex
  let appF (b : Scheme.{u}ᵒᵖ) :
      (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤ S.toSchPseudofunctor.obj ⟨b⟩ :=
    { obj := fun x => rep b x.down.as
      map := fun φ => eqToHom (congrArg (rep b) (Discrete.eq_of_hom φ))
      map_id := fun _ => (hthin b _ _).allEq _ _
      map_comp := fun _ _ => (hthin b _ _).allEq _ _ }
  let η : (Pseudofunctor.ofPresheaf.{u + 1} P).StrongTrans S.toSchPseudofunctor :=
    { app := fun b => (appF b.as).toCatHom
      naturality := fun {b b'} v => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => by
          have h1 : isoClass M mId mComp (rep b'.as (P.map v.as x.down.as)) =
              isoClass M mId mComp ((M v.as).obj (rep b.as x.down.as)) :=
            (hrep b'.as (P.map v.as x.down.as)).trans
              ((congrArg (P.map v.as) (hrep b.as x.down.as)).symm.trans
                (map_isoClass M mId mComp v.as (rep b.as x.down.as)))
          exact Classical.choice ((isoClass_eq_iff M mId mComp).mp h1))
        (fun _ => (hthin b'.as _ _).allEq _ _))
      naturality_naturality := fun _ => by
        apply Cat.Hom₂.ext; ext x; exact (hthin _ _ _).allEq _ _
      naturality_id := fun b => by
        apply Cat.Hom₂.ext; ext x; exact (hthin b.as _ _).allEq _ _
      naturality_comp := fun _ _ => by
        apply Cat.Hom₂.ext; ext x; exact (hthin _ _ _).allEq _ _ }
  have hη : ∀ U : Scheme.{u}, (η.app ⟨op U⟩).toFunctor.IsEquivalence := by
    intro U
    refine
      { faithful := ⟨fun _ => Discrete.hom_eq⟩
        full := ⟨fun {X Y} k =>
          ⟨Discrete.eqToHom ((hrep (op U) X.down.as).symm.trans
            (((isoClass_eq_iff M mId mComp).mpr ⟨@asIso _ _ _ _ k ((hGroupoid (op U)).all_isIso k)⟩).trans
              (hrep (op U) Y.down.as))),
           (hthin (op U) _ _).allEq _ _⟩⟩
        essSurj := ⟨fun Y =>
          ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := P) (op U)).symm (isoClass M mId mComp Y),
           ⟨Classical.choice ((isoClass_eq_iff M mId mComp).mp
             (hrep (op U) (isoClass M mId mComp Y)))⟩⟩⟩ }
  have hStackS : S.toSchPseudofunctor.IsStack Scheme.fppfTopology := S.isStack
  have hStackP : (Pseudofunctor.ofPresheaf.{u + 1} P).IsStack Scheme.fppfTopology :=
    (Pseudofunctor.isStack_iff_of_isEquivalence η hη).2 hStackS
  exact (Pseudofunctor.isStack_ofPresheaf_iff P Scheme.fppfTopology).1 hStackP

end HodgeAtoms.Stack
