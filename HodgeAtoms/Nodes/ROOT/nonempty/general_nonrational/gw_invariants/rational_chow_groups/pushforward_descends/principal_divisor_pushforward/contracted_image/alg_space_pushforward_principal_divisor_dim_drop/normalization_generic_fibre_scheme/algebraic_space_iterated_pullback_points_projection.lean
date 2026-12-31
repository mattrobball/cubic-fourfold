module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.representation_intertwines
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.stack_points_equivalence_homeomorph
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_closed.alg_space_transport_stack_points

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The two point projections of an iterated scheme test of algebraic spaces agree
under homeomorphisms of source and target. -/
@[blueprint "algebraic_space_iterated_pullback_points_projection"]
theorem algSpace_iterated_pullback_points_projection (X Y : AlgSpace.{u}) (g : X.obj ⟶ Y.obj)
    {T V : Scheme.{u}} (ψ : yoneda.obj T ⟶ Y.obj) (s : V ⟶ T) :
    let f : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y) := ofPresheafHom g
    let t : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace Y) :=
      ofPresheafHom (yoneda.map s ≫ ψ)
    let q := pullback.snd g ψ
    let π := stackPointsMap (X := twoFibreProductStack f t) (Y := schemeStack V)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)
    ∃ (e : @Homeomorph (Points (pullback q (yoneda.map s)))
        (dmFiniteTypeProperStacks.points (twoFibreProductStack f t)) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology _))
      (d : @Homeomorph (Points (yoneda.obj V))
        (dmFiniteTypeProperStacks.points (schemeStack V)) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology _)),
      (let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack V)) :=
          dmFiniteTypeProperStacks.pointsTopology (schemeStack V)
       d.symm ∘ π ∘ e = Points.map (pullback.snd q (yoneda.map s))) := by
  classical
  intro f t q π
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack V)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack V)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack f t)) :=
    dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack f t)
  let P := pullback q (yoneda.map s)
  have hP : IsAlgebraicSpace P :=
    pullback_is_algebraic_space (pullback_is_algebraic_space X.property Y.property g T ψ)
      (IsAlgebraicSpace.yoneda_obj T) q V (yoneda.map s)
  have hp := (IsPullback.of_hasPullback q (yoneda.map s)).paste_horiz
    (IsPullback.of_hasPullback g ψ)
  obtain ⟨R, hRP, hR⟩ := exists_spaceRep_toBase_eq (X := X) (Y := Y) (m := f) (t := t) hP
    (p₁ := pullback.fst q (yoneda.map s) ≫ pullback.fst g ψ)
    (p₂ := pullback.snd q (yoneda.map s)) hp
  -- Eliminate the equality of the representing presheaves before comparing point maps.
  suffices h : ∀ (Q : SchemePresheaf.{u}) (j : Q ⟶ yoneda.obj V) (u : R.space = Q),
      R.toBase = eqToHom u ≫ j →
      ∃ (e : @Homeomorph (Points Q)
          (dmFiniteTypeProperStacks.points (twoFibreProductStack f t)) inferInstance
          (dmFiniteTypeProperStacks.pointsTopology _))
        (d : @Homeomorph (Points (yoneda.obj V))
          (dmFiniteTypeProperStacks.points (schemeStack V)) inferInstance
          (dmFiniteTypeProperStacks.pointsTopology _)),
        d.symm ∘ π ∘ e = Points.map j from h P _ hRP hR
  rintro _ j rfl hj
  rw [eqToHom_refl, Category.id_comp] at hj
  subst j
  let A : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace A)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace A)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace (AlgSpace.ofScheme.obj V))) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace (AlgSpace.ofScheme.obj V))
  obtain ⟨e, he⟩ := points_space_agreement_homeomorph A
  obtain ⟨d, hd⟩ := points_space_agreement_homeomorph (AlgSpace.ofScheme.obj V)
  obtain ⟨a, ha⟩ := closedStackPointsEquivalenceHomeomorph
    (X := ofAlgSpace A) (Y := twoFibreProductStack f t)
    R.bicategoricalEquivalence.hom R.bicategoricalEquivalence.inv
    ⟨R.bicategoricalEquivalence.unit.symm⟩ ⟨R.bicategoricalEquivalence.counit⟩
  refine ⟨e.trans a, d, ?_⟩
  funext z
  refine Points.ind (fun b => ?_) z
  have hi : π (a (e (Points.mk b))) =
      stackPointsMap (X := ofAlgSpace A) (Y := schemeStack V)
        (ofPresheafHom R.toBase) (e (Points.mk b)) := by
    rw [ha]
    exact congrFun (closedRepresentationIntertwines (X := ofAlgSpace X) (Y := ofAlgSpace Y)
      (f := f) (t := t) R) (e (Points.mk b))
  change d.symm (π (a (e (Points.mk b)))) = Points.map R.toBase (Points.mk b)
  refine (Homeomorph.symm_apply_eq d).mpr ?_
  rw [hi, Points.map_mk, he]
  exact (stackPointsMap_apply A R.toBase b.S b.isSpecOfField
    (show ULift.{u + 1} (Discrete (A.obj.obj (op b.S))) from ⟨⟨b.x⟩⟩)).trans
    (hd ⟨b.S, b.isSpecOfField, R.toBase.app (op b.S) b.x⟩).symm

end HodgeAtoms.Stack
