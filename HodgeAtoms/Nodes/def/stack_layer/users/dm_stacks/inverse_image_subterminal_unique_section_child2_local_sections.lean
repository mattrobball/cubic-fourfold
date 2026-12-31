module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_local_lifting
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.inverse_image_subterminal_unique_section_child2_section_of_pair

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The pointwise open condition gives sections of the inverse image on an étale cover of `W`. -/
@[blueprint "inverse_image_subterminal_unique_section_child2_local_sections"]
theorem inverseImage_denseOpenSubterminal_localSections {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (hA : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hW : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t ∈ fPts ⁻¹' A) :
    ∃ S : Sieve W, S ∈ etaleTopology X.toSchPseudofunctor W ∧
      ∀ ⦃W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (i : W' ⟶ W), S.arrows i →
        Nonempty (((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (denseOpenSubterminal Y A))).obj.obj (op W')) := by
  have hLocalPair :
      ∃ S : Sieve W, S ∈ etaleTopology X.toSchPseudofunctor W ∧
        ∀ ⦃W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (i : W' ⟶ W),
          S.arrows i →
          ∃ V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
            Nonempty ((denseOpenSubterminal Y A).obj (op V)) ∧
            Nonempty (((sectionPairFunctor φ hY hX).obj V).obj.obj (op W')) :=
    inverseImage_denseOpenSubterminal_localLifting φ hX hY fPts hfPtsEq A hA W hW
  obtain ⟨S, hS, hLocalPair⟩ := hLocalPair
  refine ⟨S, hS, ?_⟩
  intro W' i hi
  obtain ⟨V, hz, hsp⟩ := hLocalPair i hi
  exact inverseImage_denseOpenSubterminal_nonempty_of_sectionPair φ hX hY A V W' hz hsp

end HodgeAtoms.Stack
