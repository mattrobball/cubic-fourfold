module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_transport
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

set_option linter.style.haveILetI false

/-- Transport affine nodal scheme charts across a 2-Cartesian square from the native
two-fibre-product projection to the top edge. -/
theorem hasAffineNodalSchemeCharts_of_isTwoCartesian
    {V U T M : StackInGroupoids.{0}}
    {k : StackInGroupoids.Hom V U}
    {π' : StackInGroupoids.Hom V T}
    {π : StackInGroupoids.Hom U M}
    {g : StackInGroupoids.Hom T M}
    (hsq : IsTwoCartesian k π' π g)
    (hc : @HodgeAtoms.hasAffineNodalSchemeCharts (twoFibreProductStack π g) T
      (TauCeti.Stack.twoFiberProduct.snd π g)) :
    HodgeAtoms.hasAffineNodalSchemeCharts π' := by
  obtain ⟨e, he, ⟨i, hi⟩, _⟩ :=
    exists_apex_equivalence_both_edges hsq
      (stackTwoFibreProductCartesianCell_isTwoCartesian π g)
  refine hasAffineNodalSchemeCharts_of_equiv e ?_ ?_ hc
  · exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 fun T => he (Opposite.op T)
  · exact Pseudofunctor.StrongTrans.isoMk
      (fun U => by
        haveI := hi U
        exact asIso (i.app U))
      (fun gg => i.naturality gg)

end HodgeAtoms.Stack
