module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

@[blueprint "def.stack_layer.users.dm_stacks.space_rep_from_iso_classes"]
theorem spaceRep_from_isoClasses {F G : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    [∀ b : Scheme.{u}ᵒᵖ,
      Small.{u} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))]
    (hAlg : IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)))
    (hGroupoid : ∀ b : Scheme.{u}ᵒᵖ,
      IsGroupoid (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))
    (hThin : ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d)) :
    Nonempty (SpaceRep f t) := by
  classical
  have hex : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (isoClassPresheaf
        (fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
        (fun b => twoFibreProductMapId.{u, u + 1} f t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)).obj b),
    ∃ c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
      isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
        (fun b => twoFibreProductMapId.{u, u + 1} f t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl) c = x :=
    fun b x => exists_isoClass_eq _ _ _ x
  choose rep hrep using hex
  refine ⟨isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl),
    hAlg, fun b => ?e, ?eq, ?nat⟩
  · refine
      { obj := fun x => rep b x.down.as
        map := fun φ => eqToHom (congrArg (rep b) (Discrete.eq_of_hom φ))
        map_id := fun x => (hThin b _ _).allEq _ _
        map_comp := fun φ ψ => (hThin b _ _).allEq _ _ }
  · intro b
    refine
      { faithful := ⟨fun {X Y} a a' _ => Discrete.hom_eq⟩
        full := ⟨fun {X Y} k => ⟨?φ, ?mapφ⟩⟩
        essSurj := ⟨?ess⟩ }
    · exact Discrete.eqToHom ((hrep b X.down.as).symm.trans
        (((isoClass_eq_iff _ _ _).mpr ⟨asIso k⟩).trans (hrep b Y.down.as)))
    · exact (hThin b _ _).allEq _ _
    · intro Y
      refine ⟨(Pseudofunctor.ofPresheaf.objEquiv
          (P := isoClassPresheaf
            (fun b : Scheme.{u}ᵒᵖ =>
              CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
            (fun b => twoFibreProductMapId.{u, u + 1} f t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) b).symm
          (isoClass (D := fun b : Scheme.{u}ᵒᵖ =>
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
            (fun b => twoFibreProductMapId.{u, u + 1} f t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl) Y), ?_⟩
      exact ⟨Classical.choice ((isoClass_eq_iff
          (D := fun b : Scheme.{u}ᵒᵖ =>
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
          (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
          (fun b => twoFibreProductMapId.{u, u + 1} f t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)).mp
            (hrep b (isoClass (D := fun b : Scheme.{u}ᵒᵖ =>
              CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
              (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
              (fun b => twoFibreProductMapId.{u, u + 1} f t b)
              (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl) Y)))⟩
  · intro b b' u
    refine NatIso.ofComponents (fun x => ?_) (fun φ => ?_)
    · have h1 : isoClass (D := fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
          (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
          (fun b => twoFibreProductMapId.{u, u + 1} f t b)
          (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)
          (rep b' ((isoClassPresheaf
            (fun b : Scheme.{u}ᵒᵖ =>
              CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
            (fun b => twoFibreProductMapId.{u, u + 1} f t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)).map u x.down.as))
        = isoClass (D := fun b : Scheme.{u}ᵒᵖ =>
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
            (fun b => twoFibreProductMapId.{u, u + 1} f t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).obj (rep b x.down.as)) :=
        (hrep b' ((isoClassPresheaf
            (fun b : Scheme.{u}ᵒᵖ =>
              CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
            (fun b => twoFibreProductMapId.{u, u + 1} f t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)).map u x.down.as)).trans
          ((congrArg ((isoClassPresheaf
            (fun b : Scheme.{u}ᵒᵖ =>
              CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
            (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
            (fun b => twoFibreProductMapId.{u, u + 1} f t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)).map u)
              (hrep b x.down.as)).symm.trans
            (map_isoClass (D := fun b : Scheme.{u}ᵒᵖ =>
              CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
              _ _ _ u (rep b x.down.as)))
      exact Classical.choice ((isoClass_eq_iff (D := fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
          _ _ _).mp h1)
    · exact (hThin b' _ _).allEq _ _

end HodgeAtoms.Stack
