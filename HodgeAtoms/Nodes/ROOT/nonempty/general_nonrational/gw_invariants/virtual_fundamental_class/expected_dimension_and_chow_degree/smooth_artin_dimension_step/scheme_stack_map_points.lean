module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # The scheme morphism underlying a map of scheme stacks -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Composing with the scheme morphism underlying a map of scheme stacks computes the map on
points. -/
theorem comp_preimage_homOfStrongTrans {U V T : Scheme.{u}}
    (F : (schemeStack U).toSchPseudofunctor.StrongTrans (schemeStack V).toSchPseudofunctor)
    (k : T ⟶ U) :
    k ≫ yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj V) F) =
      pt (yoneda.obj V) ((F.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨k⟩⟩)) := by
  have h := congrArg (fun φ : yoneda.obj U ⟶ yoneda.obj V => φ.app (op T) k)
    (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj V) F))
  exact h.trans (homOfStrongTrans_app (X := yoneda.obj U) (Y := yoneda.obj V) F (op T) k)

/-- A map of scheme stacks that is representable and smooth has a smooth underlying morphism of
schemes. -/
theorem smooth_preimage_homOfStrongTrans {U V : Scheme.{u}}
    (F : (schemeStack U).toSchPseudofunctor.StrongTrans (schemeStack V).toSchPseudofunctor)
    (hF : IsRepresentableWith (HoldsViaSome @Smooth) F) :
    Smooth (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj V) F)) := by
  apply schemeMap_smooth_of_isRepresentableSmooth
  rw [yoneda.map_preimage]
  let F' : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := F
  let G : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    ofPresheafHom (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj V) F)
  have e : F' ≅ G := Pseudofunctor.StrongTrans.isoMk
    (fun X => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (by
      obtain ⟨⟨T⟩⟩ := X
      obtain ⟨⟨k⟩⟩ := x
      exact congrArg (fun k' : (yoneda.obj V).obj (op T) =>
        (show ULift.{u + 1} (Discrete ((yoneda.obj V).obj (op T))) from ⟨⟨k'⟩⟩))
        (homOfStrongTrans_app (X := yoneda.obj U) (Y := yoneda.obj V) F (op T) k).symm))
      (fun _ => (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj V) _ _).elim _ _)))
    (fun _ => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj V) _ _).elim _ _)
  exact isRepresentableWith_of_iso e hF

end HodgeAtoms.Stack
