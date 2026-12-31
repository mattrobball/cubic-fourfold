module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_exists_unique

/-!
# The pullback of rational functions to the local rings of an étale chart

New-layer restatement (stacks over a separated Noetherian base scheme `B`, any universe `u`) of the old
`chartRationalPullback` (stated there over `Spec ℂ` at universe 0 as a `ℂ`-algebra map; nothing in
it uses the complex numbers). The map is the ring map chosen from
`chartRationalPullback_existsUnique`. The underlying morphism of a `StackOver.Hom` is its
`CategoryTheory.Over.Hom.left` (formerly `HodgeAtoms.Stack.StackOver.Hom.hom`).
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For a stack `X` over a separated Noetherian scheme `B`, an integral closed substack `W`, a
normalization datum `N` of `W` with source `S`, a representable étale surjective chart `p : h_U ⟶ S`
and a point `u` of `U`, the ring map `ρ_{p,u} : κ(S) → Frac(O_{U,u})` from the function field of `S`
(the function field of its selected coarse dense affine open) to the fraction field of the stalk of
`U` at `u`: the unique ring map with the rational-representative property of
`chartRationalPullback_existsUnique`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_rational_pullback"]
def chartRationalPullback {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    AS.2.2.1.functionField →+* FractionRing (U.presheaf.stalk u) :=
  (chartRationalPullback_existsUnique X W N U p hEt hSurj u).choose

end HodgeAtoms.Stack.IntegralSubstack
