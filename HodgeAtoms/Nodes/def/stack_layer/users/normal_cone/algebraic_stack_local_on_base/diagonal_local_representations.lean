module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_local_representation
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of the total stack is locally represented after pulling its test target into an
étale chart of the base. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_local_representations"]
theorem diagonal_local_representations
    {X E' : StackInGroupoids.{u}} {I : Type u}
    (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (π' : StackInGroupoids.Hom E' X)
    (hfib : ∀ i, IsAlgebraicStack (StackInGroupoids.twoFiberProduct π' (v i)))
    (U : Scheme.{u}) (w : StackInGroupoids.Hom (schemeStack U) E')
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) E') :
    ∃ (J : Type u) (W : J → Scheme.{u})
      (q : ∀ j, StackInGroupoids.Hom (schemeStack (W j)) (schemeStack T))
      (hq_etale : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (q j))
      (hq_joint : ∀ (x : T), ∃ (j : J)
        (R : SpaceRep (q j) (Pseudofunctor.StrongTrans.id _))
        (y : Points R.space), Points.map R.toBase y = schemePoint T x),
      ∀ j, Nonempty (SpaceRep w ((q j).vcomp t)) := by
  obtain ⟨J, W, q, i, r, hq_etale, hq_joint, hfactor⟩ :=
    diagonal_local_chart_cover V v hv_etale hv_joint π' T t
  refine ⟨J, W, q, hq_etale, hq_joint, ?_⟩
  intro j
  exact diagonal_local_chart_representation V v π' (i j) (hv_etale (i j)) (hfib (i j)) U w T t
    (W j) (q j) (r j) (hfactor j)

end HodgeAtoms.Stack
