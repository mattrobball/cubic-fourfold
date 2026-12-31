module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_local_factorization_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_thin_factored_cover
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Limits

namespace HodgeAtoms.Stack

universe u

/-- Thinness of the fibres of a 2-fibre product of stacks in groupoids descends from a
jointly surjective family of representable etale scheme tests. -/
@[blueprint "space_rep_thin_descends_etale_local"]
theorem space_rep_thin_descends_etale_local
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocalThin : ∀ i (b : Scheme.{u}ᵒᵖ),
      Quiver.IsThin (CategoricalPullback (f.app ⟨b⟩).toFunctor
        (((q i).vcomp t).app ⟨b⟩).toFunctor)) :
    ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) := by
  let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t
  have hPstack : P.IsStack Scheme.fppfTopology := by infer_instance
  have hPprestack : P.IsPrestack Scheme.fppfTopology := hPstack.toIsPrestack
  intro b c d
  refine ⟨fun α β => ?_⟩
  obtain ⟨J, V, p, hcover, hfactor⟩ :=
    space_rep_etale_local_factorization_cover U q hq_etale hq_joint c.snd
  have hd : d.snd = c.snd := by
    apply ULift.ext
    apply Discrete.ext
    exact (Discrete.eq_of_hom α.snd).symm
  exact space_rep_thin_factored_cover f t U q hlocalThin hPprestack c.snd V p hcover hfactor
    (c := c) (d := d) rfl hd α β

end HodgeAtoms.Stack
