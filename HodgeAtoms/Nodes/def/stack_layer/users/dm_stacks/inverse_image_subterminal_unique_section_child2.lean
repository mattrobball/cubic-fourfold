module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_local_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_cover_glue
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child1

/-!
# At least one section of the inverse image of the subterminal sheaf
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If every scheme point of an étale object `W` of `X` maps into the open `A`, then the
inverse image on `X` of the sheafification of the subterminal presheaf for `A` has at least
one section over `W`. -/
@[blueprint "def.stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2"]
theorem inverseImage_denseOpenSubterminal_nonempty {X Y : StackInGroupoids.{u}}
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
    Nonempty
      (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A))).obj.obj (op W)) := by
  have hSection :
      Nonempty
        (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A))).obj.obj (op W)) := by
    have hSub : ∀ (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
        Subsingleton
          (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (denseOpenSubterminal Y A))).obj.obj (op W')) := by
      intro W'
      exact inverseImage_denseOpenSubterminal_subsingleton φ hX hY A W'
    obtain ⟨S, hS, hLocal⟩ :=
      inverseImage_denseOpenSubterminal_localSections φ hX hY fPts hfPtsEq A hA W hW
    exact HodgeAtoms.Stack.sheafNonempty_of_coveringSieve
      (F := ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal Y A)))) W hSub S hS hLocal
  exact hSection

end HodgeAtoms.Stack
