module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.VCoveringRefinement
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Connected affine charts whose images are open cover a finite type
stack over a locally Noetherian scheme. -/
theorem bigJFixed_connected_chart {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X : StackOver B} (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (p : StackPoints X.X) :
    ∃ (V : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op V⟩),
      IsAffine V ∧ ConnectedSpace V ∧ IsOpen (Set.range (StackPoints.ofObj x)) ∧
        p ∈ Set.range (StackPoints.ofObj x) := by
  obtain ⟨-, A, -, ht⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX
  have : IsLocallyNoetherian A.U :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ (X.atlasStr A) ht inferInstance
  obtain ⟨-, ho, he⟩ := points_atlas_and_space_agreement.2 A
  obtain ⟨a, ha⟩ := he p
  let i := A.U.affineCover.idx a
  obtain ⟨b, hb⟩ := A.U.affineCover.covers a
  let W := A.U.affineCover.X i
  let j : W ⟶ A.U := A.U.affineCover.f i
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion j
  have hc := Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian (Y := W) b
  let C : W.Opens := ⟨connectedComponent b, hc⟩
  have hC : IsAffine C.toScheme :=
    Stacks.AlgebraicGeometry.isAffine_of_isClopen C ⟨isClosed_connectedComponent, hc⟩
  have hconn : ConnectedSpace C.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := b))
  let f : C.toScheme ⟶ A.U := C.ι ≫ j
  let t : StackInGroupoids.Hom (schemeStack C.toScheme) X.X :=
    (Pseudofunctor.ofPresheafMap (yoneda.map f)).vcomp A.map
  let x := (t.app ⟨op C.toScheme⟩).toFunctor.obj ⟨⟨𝟙 C.toScheme⟩⟩
  have heq : StackPoints.ofObj (X := X.X) x = StackPoints.ofScheme A.map ∘ f := by
    funext w
    exact (StackPoints.ofScheme_eq_ofObj t w).symm.trans
      (StackPoints.ofScheme_precomp A.map f w)
  refine ⟨C.toScheme, x, hC, hconn, ?_, ?_⟩
  · rw [heq, Set.range_comp]
    exact ho _ f.isOpenEmbedding.isOpen_range
  · rw [heq]
    refine ⟨⟨b, mem_connectedComponent⟩, ?_⟩
    change StackPoints.ofScheme A.map (A.U.affineCover.f i b) = p
    rw [hb]
    exact ha

end HodgeAtoms
