module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.open_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.factor_through
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.scheme_map

/-!
# An open substack pulls back to an open of a chart

Step of `chartRationalPullback_regularRepresentative`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `j : V ⟶ S` be a representable open immersion of stacks over `B` with point map `f_V`
compatible with `j`, `g : V ⟶ 𝔸¹_B` a morphism over `B`, and `p : h_U ⟶ S` a morphism from a
scheme. The points of `U` whose image in `|S|` lies in the image of `f_V` form an open `O` of `U`;
`p` restricted to `O` factors through `V` as `t_O`, up to an invertible modification, and
`g ∘ t_O` is the stack map of a scheme morphism `γ_O : O ⟶ 𝔸¹_B`, up to an invertible
modification. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_open_restriction"]
theorem chartRegularRep_openRestriction {B : Scheme.{u}} (S V : StackOver B)
    (jV : StackOver.Hom V S) (_hjV : dmStackOpenImmersion S V jV)
    (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points S.X)
    (_hfV : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
      fV (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme S.X T (t.vcomp jV.left) s)
    (g : StackOver.Hom V
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (𝔸(PUnit.{u + 1}; B) ↘ B)))))
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) S.X) :
    ∃ (O : U.Opens)
      (_hO : (O : Set U) = {x | ∃ v, fV v =
        dmFiniteTypeProperStacks.pointOfScheme S.X U p x})
      (tO : StackInGroupoids.Hom (schemeStack O.toScheme) V.X)
      (γO : O.toScheme ⟶ 𝔸(PUnit.{u + 1}; B)),
      Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp jV.left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)).vcomp
          p)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification (tO.vcomp g.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γO))) := by
  let hImm : representableOpenImmersion S.X.toSchPseudofunctor V.X.toSchPseudofunctor jV.left :=
    _hjV.2.2.2.2.2.2
  obtain ⟨O, hO⟩ :=
    chartRegularRep_openRestriction_openSubset jV.left hImm fV _hfV U p
  obtain ⟨tO, hFactor⟩ :=
    chartRegularRep_openRestriction_factorThrough jV.left hImm fV _hfV U p O hO
  obtain ⟨γO, hCoordinate⟩ :=
    chartRegularRep_openRestriction_schemeMap (tO.vcomp g.left)
  exact ⟨O, hO, tO, γO, hFactor, hCoordinate⟩

end HodgeAtoms.Stack.IntegralSubstack
