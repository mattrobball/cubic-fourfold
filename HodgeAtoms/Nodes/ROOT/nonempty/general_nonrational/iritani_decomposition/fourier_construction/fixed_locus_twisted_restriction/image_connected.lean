module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.Topology.Connected.Basic

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- The closed scheme representing the image of a connected component
is itself connected. Only field tests are used in the comparison of ranges. -/
theorem bigJFixed_image_connected {G : StackInGroupoids.{0}} {Y Z : Scheme.{0}}
    (f : StackInGroupoids.Hom G (schemeStack Y)) (hf : Stack.IsClosedImmersion f)
    [ConnectedSpace (StackPoints G)] (i : Z ⟶ Y) [IsClosedImmersion i]
    (h : ∀ (U : Scheme.{0}) (a : U ⟶ Y),
      (∃ w, ((f.app ⟨op U⟩).toFunctor.obj w).down.as = a) ↔ ∃ b : U ⟶ Z, b ≫ i = a) :
    ConnectedSpace Z := by
  have he : Set.range (stackPointsMap f) = Set.range (stackPointsMap (schemeStackMap i)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      induction p using Quot.ind with
      | mk x =>
        obtain ⟨U,hU,w⟩ := x
        obtain ⟨b,hb⟩ := (h U _).mp ⟨w,rfl⟩
        refine ⟨Quot.mk _ ⟨U,hU,⟨⟨b⟩⟩⟩,?_⟩
        refine (stackPointsMap_mk (schemeStackMap i) U hU ⟨⟨b⟩⟩).trans
          (Eq.trans ?_ (stackPointsMap_mk f U hU w).symm)
        rw [schemeStackMap_def]
        have hw : (⟨⟨b ≫ i⟩⟩ : ULift.{1} (Discrete (U ⟶ Y))) =
            (f.app ⟨op U⟩).toFunctor.obj w := ULift.ext (Discrete.ext hb)
        rw [← hw]
        rfl
    · rintro _ ⟨p,rfl⟩
      induction p using Quot.ind with
      | mk x =>
        obtain ⟨U,hU,b⟩ := x
        obtain ⟨w,hw⟩ := (h U _).mpr ⟨b.down.as,rfl⟩
        refine ⟨Quot.mk _ ⟨U,hU,w⟩,?_⟩
        rw [stackPointsMap_mk f U hU w, stackPointsMap_mk (schemeStackMap i) U hU, schemeStackMap_def]
        have hb : (f.app ⟨op U⟩).toFunctor.obj w =
            (⟨⟨b.down.as ≫ i⟩⟩ : ULift.{1} (Discrete (U ⟶ Y))) := ULift.ext (Discrete.ext hw)
        rw [hb]
        rfl
  let a : StackPoints G → StackPoints (schemeStack Y) := stackPointsMap f
  have ha : Topology.IsEmbedding a := stackPointsMap_isEmbedding_of_isClosedImmersion f hf
  have hc : IsConnected (Set.range a) := isConnected_range ha.continuous
  have eq : Set.range a = StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor) '' Set.range i :=
    he.trans (range_stackPointsMap_schemeStackMap i)
  rw [eq] at hc
  apply connectedSpace_iff_univ.mpr
  apply (i.isClosedEmbedding.isEmbedding.isInducing.isConnected_image).mp
  rw [Set.image_univ]
  exact (isHomeomorph_stackPointsOfScheme_id Y).isEmbedding.isInducing.isConnected_image.mp hc

end HodgeAtoms
