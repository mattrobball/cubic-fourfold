module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_base_morphism_descent
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fiber_morphism_descent

@[expose] public section

open CategoryTheory Opposite Pseudofunctor

namespace HodgeAtoms.Stack

universe vc uc v u

/-- Descent of morphisms for the total pseudofunctor. -/
@[blueprint "total_stack_is_prestack"]
theorem totalStack_isPrestack {C : Type uc} [Category.{vc} C] (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hX : X.IsStack K)
    (hP : P.IsStack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K)) :
    (totalStack P).IsPrestack K := by
  classical
  have hPpre : P.IsPrestack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) :=
    hP.toIsPrestack
  refine Pseudofunctor.IsPrestack.of_isPrestackFor ?_
  intro S R hR
  rw [Pseudofunctor.isPrestackFor_iff]
  let D := (totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)
  let base := fun {E E'} (φ : D.obj E ⟶ D.obj E') =>
    totalStack_baseMorphismDescent K X P hX R hR E E' φ
  let fiber := fun {E E'} (φ : D.obj E ⟶ D.obj E') a ha =>
    totalStack_fiberMorphismDescent K X P hPpre R hR E E' φ a ha
  let build {E E'} (φ : D.obj E ⟶ D.obj E') : E ⟶ E' := by
    let hbase := base φ
    let a := Classical.choose hbase.exists
    have ha := Classical.choose_spec hbase.exists
    let hfiber := fiber φ a ha
    exact Classical.choose hfiber.exists
  refine ⟨{ preimage := fun {E E'} φ => build φ, map_preimage := ?_, preimage_map := ?_ }⟩
  · intro E E' φ
    apply Pseudofunctor.DescentData.hom_ext
    intro f
    dsimp [build]
    let hbase := base φ
    let a := Classical.choose hbase.exists
    have ha := Classical.choose_spec hbase.exists
    let hfiber := fiber φ a ha
    exact (Classical.choose_spec hfiber.exists).2 f
  · intro E E' m
    dsimp [build]
    let hbase := base (D.map m)
    let a := Classical.choose hbase.exists
    have ha := Classical.choose_spec hbase.exists
    have hm_base : ∀ f : R.arrows.category,
        (X.map f.obj.hom.op.toLoc).toFunctor.map m.base =
          ((D.map m).hom f).base := by
      intro f
      change (X.map f.obj.hom.op.toLoc).toFunctor.map m.base =
        (((totalStack P).map f.obj.hom.op.toLoc).toFunctor.map m).base
      rfl
    have hma : m.base = a := (hbase.unique ha hm_base).symm
    let hfiber := fiber (D.map m) a ha
    have hprop : m.base = a ∧
        ∀ f : R.arrows.category,
          ((totalStack P).map f.obj.hom.op.toLoc).toFunctor.map m = (D.map m).hom f := by
      constructor
      · exact hma
      · intro f
        rfl
    exact hfiber.unique (Classical.choose_spec hfiber.exists) hprop

end HodgeAtoms.Stack
