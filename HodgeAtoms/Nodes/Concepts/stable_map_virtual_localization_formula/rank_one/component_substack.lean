module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import StacksFrontier.Topology.Noetherian.LocallyConnected
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- An equivariant DM stack over a field has finitely many connected components of stack points. -/
theorem finite_connectedComponents_equivariant {k : Type} [Field k] {r : ℕ}
    (X : Stack.AffineEquivariantDMStack k r) :
    Finite (ConnectedComponents (Stack.StackPoints X.toStackOver.X)) :=
  Stack.finite_connectedComponents_of_finiteTypeStack X.toStackOver X.isDM.2.2

/-- An isomorphism in a fibre does not change the stack point of an object. -/
theorem stackPoints_ofObj_eq_of_iso {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {z z' : Y.toSchPseudofunctor.obj (.mk (op T))} (i : z ≅ z') (t : T) :
    Stack.StackPoints.ofObj z t = Stack.StackPoints.ofObj z' t := by
  rw [Stack.StackPoints.ofObj_eq_quot_mk, Stack.StackPoints.ofObj_eq_quot_mk]
  refine Quot.sound ⟨Spec (T.residueField t),
    ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Y.toSchPseudofunctor.map (𝟙 (Spec (T.residueField t))).op.toLoc).toFunctor.mapIso
    ((Y.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso i)

/-- Each connected component of an equivariant DM stack is cut out by a closed substack
whose objects are those all of whose stack points lie in the component. -/
theorem exists_componentSubstack {k : Type} [Field k] {r : ℕ}
    (X : Stack.AffineEquivariantDMStack k r)
    [Finite (ConnectedComponents (Stack.StackPoints X.toStackOver.X))]
    (c : ConnectedComponents (Stack.StackPoints X.toStackOver.X)) :
    ∃ W : Stack.ClosedSubstack X.toStackOver.X,
      letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
      Stack.IsStackConnectedComponentInclusion (F := W.toStack) (X := X.toStackOver.X)
        W.objects.ι c ∧
      ∀ (S : Scheme.{0}) (x : X.toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩),
        W.objects.prop ⟨op S⟩ x ↔ ∀ t : S,
          ConnectedComponents.mk (Stack.StackPoints.ofObj x t) = c := by
  classical
  have stackPoints_ofObj_eq_mk : ∀ {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
      (hS : IsSpecOfField S)
      (x : Y.toSchPseudofunctor.obj (.mk (op S))) (s : S),
      Stack.StackPoints.ofObj x s = Stack.StackPoints.mk ⟨S, hS, x⟩ := by
    intro Y S hS x s
    rw [Stack.StackPoints.ofObj_eq_quot_mk]
    let L : Scheme.{0} := Spec (S.residueField s)
    let hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let i : L ⟶ S := S.fromSpecResidueField s
    let y : Y.toSchPseudofunctor.obj (.mk (op L)) :=
      (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
    change (Quot.mk _ ⟨L, hL, y⟩ : Stack.StackPoints Y) =
      Quot.mk _ ⟨S, hS, x⟩
    refine Quot.sound ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
    exact (CategoryTheory.Cat.Hom.toNatIso
      (Y.toSchPseudofunctor.mapId (.mk (op L)))).app y
  have isClopen_component_fiber : ∀ {Y : StackInGroupoids.{0}}
      [Finite (ConnectedComponents (Stack.StackPoints Y))]
      (d : ConnectedComponents (Stack.StackPoints Y)),
      IsClopen {y : Stack.StackPoints Y | ConnectedComponents.mk y = d} := by
    intro Y _ d
    obtain ⟨x0, rfl⟩ := ConnectedComponents.surjective_coe d
    have hset : {y : Stack.StackPoints Y | ConnectedComponents.mk y = ConnectedComponents.mk x0} =
        connectedComponent x0 := by
      ext y
      rw [Set.mem_setOf_eq, ConnectedComponents.coe_eq_coe']
    rw [hset]
    exact Stacks.TopologicalSpace.isClopen_connectedComponent_of_finite_connectedComponents x0
  let P : X.toStackOver.X.toSchPseudofunctor.ObjectProperty :=
    { prop := fun T x => ∀ t : T.as.unop,
        ConnectedComponents.mk (Stack.StackPoints.ofObj x t) = c }
  haveI : P.IsClosedUnderIsomorphisms :=
    { isClosedUnderIsomorphisms := fun T => ⟨by
        intro x y e hx t
        rw [← stackPoints_ofObj_eq_of_iso e t]
        exact hx t⟩ }
  haveI : P.IsClosedUnderMapObj :=
    { map_obj := fun {T S x} hx g => by
        intro t
        change ConnectedComponents.mk
          (Stack.StackPoints.ofObj ((X.toStackOver.X.toSchPseudofunctor.map g).toFunctor.obj x) t) = c
        rw [show (X.toStackOver.X.toSchPseudofunctor.map g).toFunctor.obj x =
          (X.toStackOver.X.toSchPseudofunctor.map g.as.unop.op.toLoc).toFunctor.obj x from rfl]
        rw [Stack.ofObj_map g.as.unop x t]
        exact hx (g.as.unop t) }
  have hW : ∀ (T : Scheme.{0}) (x : X.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩), ∃ W : T.Opens,
      IsClosed (W : Set T) ∧ ∀ (V : Scheme.{0}) (g : V ⟶ T),
        P.prop ⟨op V⟩ ((X.toStackOver.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ↔
          ∀ v : V, g v ∈ W := by
    intro T x
    let S : Set T := {t : T | ConnectedComponents.mk (Stack.StackPoints.ofObj x t) = c}
    have hclopen : IsClopen S :=
      (isClopen_component_fiber (Y := X.toStackOver.X) c).preimage (Stack.ofObj_continuous x)
    refine ⟨⟨S, hclopen.isOpen⟩, hclopen.isClosed, fun V g => ?_⟩
    change (∀ v : V, ConnectedComponents.mk
        (Stack.StackPoints.ofObj ((X.toStackOver.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) v) = c) ↔
      ∀ v : V, g v ∈ S
    refine forall_congr' fun v => ?_
    rw [Stack.ofObj_map g x v]
    exact Iff.rfl
  obtain ⟨hs, hclosed, hopen⟩ := Stack.exists_isStack_isClosedImmersion_of_clopen_loci P hW
  let W : Stack.ClosedSubstack X.toStackOver.X :=
    { objects := P
      isClosedUnderIsomorphisms := inferInstance
      isClosedUnderMapObj := inferInstance
      isStack := hs
      isClosedImmersion := hclosed }
  letI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
  refine ⟨W, ?_, fun T x => Iff.rfl⟩
  refine Stack.isStackConnectedComponentInclusion_mk (F := W.toStack) (X := X.toStackOver.X)
    (i := W.objects.ι) (c := c) hopen hclosed ?_
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := Stack.StackPoints.exists_rep z
    rcases a with ⟨S, hS, x⟩
    have hpt : Stack.stackPointsMap (X := W.toStack) (Y := X.toStackOver.X) W.objects.ι
        (Stack.StackPoints.mk ⟨S, hS, x⟩) =
        Stack.StackPoints.mk ⟨S, hS, x.obj⟩ := by
      change Stack.stackPointsMap (X := W.toStack) (Y := X.toStackOver.X) W.objects.ι
        (Quot.mk _ ⟨S, hS, x⟩) = Quot.mk _ ⟨S, hS, x.obj⟩
      rw [Stack.stackPointsMap_mk (X := W.toStack) (Y := X.toStackOver.X) W.objects.ι S hS x]
      rfl
    rw [hpt]
    change ConnectedComponents.mk (Stack.StackPoints.mk ⟨S, hS, x.obj⟩ :
      Stack.StackPoints X.toStackOver.X) = c
    obtain ⟨s0⟩ := Stack.nonempty_of_isSpecOfField hS
    rw [← stackPoints_ofObj_eq_mk hS x.obj s0]
    exact x.property s0
  · intro hy
    obtain ⟨a, rfl⟩ := Stack.StackPoints.exists_rep y
    rcases a with ⟨S, hS, x⟩
    have hprop : P.prop ⟨op S⟩ x := fun s => by
      have h := congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_mk hS x s)
      exact h.trans hy
    refine ⟨Stack.StackPoints.mk (X := W.toStack)
      ⟨S, hS, { obj := x, property := hprop }⟩, ?_⟩
    have hpt : Stack.stackPointsMap (X := W.toStack) (Y := X.toStackOver.X) W.objects.ι
        (Stack.StackPoints.mk (X := W.toStack)
          ⟨S, hS, { obj := x, property := hprop }⟩) =
        Stack.StackPoints.mk ⟨S, hS, x⟩ := by
      change Stack.stackPointsMap (X := W.toStack) (Y := X.toStackOver.X) W.objects.ι
        (Quot.mk _ ⟨S, hS, { obj := x, property := hprop }⟩) =
        Quot.mk _ ⟨S, hS, x⟩
      rw [Stack.stackPointsMap_mk (X := W.toStack) (Y := X.toStackOver.X) W.objects.ι S hS
        { obj := x, property := hprop }]
      rfl
    exact hpt

end HodgeAtoms
