module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

/-- The induced numerical pushforward along the identity morphism is the identity. -/
@[blueprint "HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_id"]
theorem properNumericalCurvePushforward_id
    {K : Type*} [Field K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsProper v] :
    properNumericalCurvePushforward (v := v) (w := v) (𝟙 V) (Category.id_comp v) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro δ
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective δ
  rw [properNumericalCurvePushforward_mk, AddMonoidHom.id_apply]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  exact AlgebraicCycle.map_id (fun x : V => Order.height x) z.1

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
