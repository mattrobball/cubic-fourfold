module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

/-!
# A morphism with a coarse degree has dense image on points

Step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_image_dimension`:
the dense image is the one recorded for the coarse morphism in the definition of
`HasCoarseDegree` (dense image on the points of the selected coarse spaces, with the
compatible dense affine opens), transported to the point space of `V` along the coarse
maps of `W` and `V` (homeomorphisms on points) and the agreement of the points of an
algebraic space with its points as a stack. The modification `π_W ≫ f ≅ r ≫ π_V` identifies
the two images on field representatives. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Let `k` be a field, `W`, `V` integral closed substacks of stacks `X`, `Y` over
`Spec k`, and `r : W ⟶ V` a morphism over `k` with a coarse degree. Then the
classes of the images of the field points of `W` under `r` are dense in `|V|`. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_dense_image"]
theorem HasCoarseDegree.dense_image {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    {W : IntegralClosedSubstack X} {V : IntegralClosedSubstack Y}
    (r : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y)) (d : ℕ)
    (_hdeg : HasCoarseDegree W V r d) :
    @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          (Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            StackPoints V.W.toStack))} := by
  classical
  let a := selectedCoarseDenseAffineOpen X W
  let b := selectedCoarseDenseAffineOpen Y V
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver Y).X) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace a.1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace a.1.left)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace b.1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace b.1.left)
  obtain ⟨A, B, g, -, -, -, f, jA, jB, hfDense, ⟨mod⟩, -⟩ := _hdeg
  obtain ⟨eW, heW⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver X)
    a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2.1 a.1.left a.2.1.left a.2.2.2.2.2.2.2.1
  obtain ⟨eV, heV⟩ := coarseMap_pointsHomeomorph_overBase (V.W.toStackOver Y)
    b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2.1 b.1.left b.2.1.left b.2.2.2.2.2.2.2.1
  obtain ⟨pW, hpW⟩ := points_space_agreement_homeomorph a.1.left
  obtain ⟨pV, hpV⟩ := points_space_agreement_homeomorph b.1.left
  -- the comparison map from the points of the coarse space of `V` to `|V|`
  let G : Points b.1.left.obj → dmFiniteTypeProperStacks.points V.W.toStack :=
    fun z => eV.symm (pV z)
  have hGc : Continuous G := eV.symm.continuous.comp pV.continuous
  have hGd : DenseRange G := (eV.symm.surjective.comp pV.surjective).denseRange
  refine (hGd.dense_image hGc hfDense).mono ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  induction w using Points.ind with
  | mk c =>
    obtain ⟨q, hq⟩ := eW.surjective (pW (Points.mk c))
    induction q using Quot.ind with
    | mk x =>
      refine ⟨x, ?_⟩
      have hc : Points.mk c = Points.mk (⟨x.S, x.isSpecOfField,
          pt a.1.left.obj ((a.2.1.left.app ⟨op x.S⟩).toFunctor.obj x.x)⟩ :
            FieldPoint a.1.left.obj) := by
        apply pW.injective
        refine hq.symm.trans ?_
        rw [hpW]
        exact heW x
      have hnat : f.left.hom.app (op x.S)
            (pt a.1.left.obj ((a.2.1.left.app ⟨op x.S⟩).toFunctor.obj x.x)) =
          pt b.1.left.obj ((b.2.1.left.app ⟨op x.S⟩).toFunctor.obj
            ((r.left.app ⟨op x.S⟩).toFunctor.obj x.x)) :=
        hom_eq b.1.left.obj ((mod.app ⟨op x.S⟩).toNatTrans.app x.x)
      show eV.symm (pV (Points.map f.left.hom (Points.mk c))) = _
      rw [hc, Points.map_mk]
      apply (Homeomorph.symm_apply_eq eV).mpr
      refine (hpV _).trans (Eq.trans ?_
        (heV ⟨x.S, x.isSpecOfField, (r.left.app ⟨op x.S⟩).toFunctor.obj x.x⟩).symm)
      exact congrArg (fun t => (Quot.mk _ ⟨x.S, x.isSpecOfField,
        (show ULift.{u + 1} (Discrete (b.1.left.obj.obj (op x.S))) from ⟨⟨t⟩⟩)⟩ :
          StackPoints (ofAlgSpace b.1.left))) hnat

end HodgeAtoms.Stack
