module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

/-!
# A closed substack containing every object

The inclusion of a closed substack which contains every object of the ambient stack is an
isomorphism.
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inclusion of a closed substack which contains every object of the ambient stack is an
isomorphism. -/
theorem ClosedSubstack.isIso_inclusionOver_left_of_forall
    {S : Scheme.{u}} (V : StackOver S) (C : ClosedSubstack V.X)
    (hAll : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : V.X.toSchPseudofunctor.obj T),
      C.objects.prop T w) :
    IsIso (ClosedSubstack.inclusionOver V C).left := by
  let P : V.X.toSchPseudofunctor.ObjectProperty := C.objects
  have : P.IsClosedUnderMapObj := C.isClosedUnderMapObj
  let invApp (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      V.X.toSchPseudofunctor.obj T ⥤ P.fullsubcategory.obj T :=
    { obj := fun x => ⟨x, hAll T x⟩
      map := fun f => ObjectProperty.homMk f
      map_id := fun _ => ObjectProperty.hom_ext _ rfl
      map_comp := fun _ _ => ObjectProperty.hom_ext _ rfl }
  let invTrans : Pseudofunctor.StrongTrans V.X.toSchPseudofunctor P.fullsubcategory :=
    { app := fun T => (invApp T).toCatHom
      naturality := fun f =>
        Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          apply ObjectProperty.hom_ext
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
      naturality_naturality := fun η => by
        ext x
        apply ObjectProperty.hom_ext
        change ((V.X.toSchPseudofunctor.map₂ η).toNatTrans.app x) ≫ 𝟙 _ =
          𝟙 _ ≫ ((V.X.toSchPseudofunctor.map₂ η).toNatTrans.app x)
        rw [Category.comp_id, Category.id_comp]
      naturality_id := fun T => by
        ext x
        apply ObjectProperty.hom_ext
        change 𝟙 _ ≫ ((V.X.toSchPseudofunctor.mapId T).hom.toNatTrans.app x) =
          ((V.X.toSchPseudofunctor.mapId T).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, Category.comp_id]
      naturality_comp := fun f g => by
        ext x
        apply ObjectProperty.hom_ext
        simp [invApp]
        change 𝟙 _ ≫ ((V.X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) =
          ((V.X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
            𝟙 _ ≫ ((V.X.toSchPseudofunctor.map g).toFunctor.map (𝟙 _))
        simp }
  refine ⟨⟨invTrans, ?_, ?_⟩⟩
  · change Pseudofunctor.StrongTrans.vcomp P.ι invTrans = Pseudofunctor.StrongTrans.id _
    refine HodgeAtoms.cat_strongTrans_ext ?_ ?_
    · intro T
      apply Cat.Hom.ext
      refine Functor.hext (fun x => rfl) (fun x y f => HEq.rfl)
    · intro a b u x
      refine heq_of_eq ?_
      apply ObjectProperty.hom_ext
      simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.id, invTrans, invApp,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
        Bicategory.Strict.rightUnitor_eqToIso]
      change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
      simp
  · change Pseudofunctor.StrongTrans.vcomp invTrans P.ι = Pseudofunctor.StrongTrans.id _
    refine HodgeAtoms.cat_strongTrans_ext ?_ ?_
    · intro T
      apply Cat.Hom.ext
      refine Functor.hext (fun x => rfl) (fun x y f => HEq.rfl)
    · intro a b u x
      refine heq_of_eq ?_
      simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.id, invTrans, invApp,
        Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
        Bicategory.Strict.rightUnitor_eqToIso]
      change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
      simp

end HodgeAtoms.Stack
