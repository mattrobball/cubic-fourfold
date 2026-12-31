module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product of a scheme morphism with the identity of its target is represented by
the source scheme itself, with projection the scheme morphism. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_scheme_space_rep"]
theorem diagonal_chart_cover_scheme_spaceRep {W T : Scheme.{u}} (g : W ⟶ T) :
    ∃ R : SpaceRep
        (ofPresheafHom (yoneda.map g) :
          (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.id _),
      ∃ e : R.space = yoneda.obj W, R.toBase = eqToHom e ≫ yoneda.map g := by
  obtain ⟨R, e, he⟩ := exists_spaceRep_toBase_eq (P := yoneda.obj W)
    (m := (ofPresheafHom (yoneda.map g) :
      (ofAlgSpace (AlgSpace.ofScheme.obj W)).Hom (ofAlgSpace (AlgSpace.ofScheme.obj T))))
    (t := Pseudofunctor.StrongTrans.id _)
    (p₁ := 𝟙 (yoneda.obj W)) (p₂ := yoneda.map g)
    (IsAlgebraicSpace.yoneda_obj W) IsPullback.of_id_fst
  exact ⟨R, e, he⟩

end HodgeAtoms.Stack
