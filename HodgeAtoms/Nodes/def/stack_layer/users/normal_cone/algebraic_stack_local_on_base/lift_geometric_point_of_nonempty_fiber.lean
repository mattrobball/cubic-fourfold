module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import TauCeti.AlgebraicGeometry.RationalPoint.Image

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nonempty test space with a locally finite type chart over an algebraically closed
field supplies an actual lift in the fibre, even if the point and the chart are given
on different representations of the same product. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.lift_geometric_point_of_nonempty_fiber"]
theorem lift_geometricPoint_of_nonempty_fiber
    {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    {K : Type u} [Field K] [IsAlgClosed K]
    (t : (schemeStack (Spec (.of K))).toSchPseudofunctor.StrongTrans G)
    (R : SpaceRep f t) (y : Points R.space) (Q : SpaceRep f t)
    (p : EtalePresentation Q.space)
    (hp : LocallyOfFiniteType (yoneda.preimage (p.a ≫ Q.toBase))) :
    ∃ x : F.obj ⟨op (Spec (.of K))⟩,
      Nonempty ((f.app ⟨op (Spec (.of K))⟩).toFunctor.obj x ≅
        (t.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from ⟨⟨𝟙 _⟩⟩)) := by
  let S : Scheme.{u} := Spec (.of K)
  obtain ⟨e, -⟩ := spaceRep_space_iso R Q
  obtain ⟨z, -⟩ := etaleAtlas_points_surjective p.a p.isEtaleAtlas (Points.map e.hom y)
  obtain ⟨b, hb, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem
    (yoneda.preimage (p.a ≫ Q.toBase)) ⟨z, Set.mem_univ _⟩
  let q := p.a.app (op S) b
  have hq : Q.toBase.app (op S) q = 𝟙 S := by
    have eq := congrArg (fun a : yoneda.obj p.U ⟶ yoneda.obj S => a.app (op S) b)
      (yoneda.map_preimage (p.a ≫ Q.toBase))
    exact eq.symm.trans hb
  have hs : (Q.objOf q).snd =
      (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).injective
    exact (Q.toBase_app (op S) q).symm.trans hq
  exact ⟨(Q.objOf q).fst, ⟨(Q.objOf q).iso ≪≫
    (t.app ⟨op S⟩).toFunctor.mapIso (eqToIso hs)⟩⟩

end HodgeAtoms.Stack
