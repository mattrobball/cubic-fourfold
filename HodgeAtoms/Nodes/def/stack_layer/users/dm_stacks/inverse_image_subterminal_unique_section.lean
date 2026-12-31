module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2

/-!
# The inverse image of the subterminal sheaf of an open subset has one section over the étale
objects lying over its preimage
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `φ : X ⟶ Y` be a morphism of Deligne-Mumford stacks in groupoids, with induced étale
geometric morphism `f = φ_et` (the geometric part of the induced étale ringed-topos morphism),
and let `F : |X| → |Y|` be the map of point spaces induced by `φ` (it sends the point given by a
scheme point `s` of `T` and `t : h_T ⟶ X` to the point given by `s` and `h_T ⟶ X ⟶ Y`). Let `A`
be an open subset of `|Y|` and `a Z_A` the sheafification of the subterminal presheaf of `A` on
`Y_et`. Then over every étale object `W` of `X` all of whose scheme points land in `F⁻¹(A)`, the
inverse-image sheaf `f⁻¹(a Z_A)` has exactly one section. -/
@[blueprint "def.stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section"]
theorem inverseImage_denseOpenSubterminal_unique {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
      (s : T), fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (hA : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hW : ∀ (T : AlgebraicGeometry.Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t ∈ fPts ⁻¹' A) :
    Nonempty (Unique
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))).obj.obj (op W))) := by
  have h1 := inverseImage_denseOpenSubterminal_subsingleton φ hX hY A W
  have h2 := inverseImage_denseOpenSubterminal_nonempty φ hX hY fPts hfPtsEq A hA W hW
  obtain ⟨x⟩ := h2
  haveI : Subsingleton
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))).obj.obj (op W)) := h1
  haveI : Inhabited
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))).obj.obj (op W)) := ⟨x⟩
  exact ⟨{ default := x, uniq := fun y => Subsingleton.elim y x }⟩

end HodgeAtoms.Stack
