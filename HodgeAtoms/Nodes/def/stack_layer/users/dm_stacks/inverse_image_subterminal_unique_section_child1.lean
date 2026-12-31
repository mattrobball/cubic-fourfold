module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Subterminal

/-!
# At most one section of the inverse image of the subterminal sheaf
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The inverse image of the sheafification of the subterminal presheaf `Z_A` has at most one
section over every étale object: `Z_A` is subterminal, sheafification and inverse image both
preserve finite limits, hence preserve monomorphisms into the terminal object and subterminal
objects. -/
@[blueprint "def.stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child1"]
theorem inverseImage_denseOpenSubterminal_subsingleton {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Subsingleton
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))).obj.obj (op W)) := by
  have hZ : IsSubterminal (denseOpenSubterminal Y A) := by
    intro Z' f g
    ext V
    haveI : Subsingleton ((denseOpenSubterminal Y A).obj V) := by
      constructor
      rintro ⟨a⟩ ⟨b⟩
      cases a
      cases b
      rfl
    exact Subsingleton.elim _ _
  have hFZ : IsSubterminal
      ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
        (denseOpenSubterminal Y A)) := by
    have hT : Limits.IsTerminal
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (⊤_ ((AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)))) :=
      Limits.isLimitOfHasTerminalOfPreservesLimit _
    haveI : Mono (Limits.terminal.from (denseOpenSubterminal Y A)) := hZ.mono_terminal_from
    have hmono : Mono
        (((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
          (Limits.terminal.from (denseOpenSubterminal Y A)))) :=
      Functor.PreservesMonomorphisms.preserves _
    haveI : Mono (hT.from
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))) := by
      have heq : hT.from
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A)) =
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
            (Limits.terminal.from (denseOpenSubterminal Y A))) := hT.hom_ext _ _
      rw [heq]
      exact hmono
    exact isSubterminal_of_mono_isTerminal_from hT
  have hS : IsSubterminal
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A)))) := by
    haveI := (inducedEtaleRingedToposMorphism φ hY hX).geometric.preservesFiniteLimits
    have hT : Limits.IsTerminal
        (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          (⊤_ (Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)))))) :=
      Limits.isLimitOfHasTerminalOfPreservesLimit _
    haveI : Mono (Limits.terminal.from
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))) := hFZ.mono_terminal_from
    have hmono : Mono
        (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
          (Limits.terminal.from
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (denseOpenSubterminal Y A))))) :=
      Functor.PreservesMonomorphisms.preserves _
    haveI : Mono (hT.from
        (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A))))) := by
      have heq : hT.from
          (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (denseOpenSubterminal Y A)))) =
          (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
            (Limits.terminal.from
              ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
                (denseOpenSubterminal Y A))))) := hT.hom_ext _ _
      rw [heq]
      exact hmono
    exact isSubterminal_of_mono_isTerminal_from hT
  let e : (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))).obj.obj (op W)) ≃
      (((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W)) ⟶
        ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A)))) :=
    yonedaEquiv.symm.trans
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv
        (yoneda.obj W)
        ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A)))).symm
  haveI : Subsingleton
      (((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W)) ⟶
        ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A)))) := ⟨fun f g => hS f g⟩
  exact ⟨fun a b => e.injective (Subsingleton.elim (e a) (e b))⟩

end HodgeAtoms.Stack
