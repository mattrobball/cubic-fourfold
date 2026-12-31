module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The height of a generic point of an irreducible component of an étale surjective atlas
of an integral closed substack over a field is the dimension of the substack. -/
@[blueprint "dm_stack_atlas_generic_point_height"]
theorem atlas_generic_point_height
    (K : Type u) [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (I : IntegralClosedSubstack X) (d : ℕ) (hd : I.dimension = (d : WithBot ℕ∞))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) I.W.toStack)
    (hte : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (x : T) (hx : x ∈ genericPoints T) :
    Order.height x = (d : ℕ∞) := by
  have hC : closure ({x} : Set T) ∈ irreducibleComponents T := hx
  have hdim : topologicalKrullDim (closure ({x} : Set T)) = (d : WithBot ℕ∞) := by
    have h := IntegralSubstack.atlas_isPureDimensional K X I d hd T t hte hts
    exact TauCeti.isPureDimensional_iff.mp h _ hC
  have hheight := TauCeti.height_eq_topologicalKrullDim_closure_singleton x
  rw [hdim] at hheight
  exact_mod_cast hheight

end HodgeAtoms.Stack
