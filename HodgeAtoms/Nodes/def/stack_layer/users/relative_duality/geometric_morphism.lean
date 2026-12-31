module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.pullback_preservation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.global_coproduct_epimorphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u

/-!
# The geometric morphism of étale topoi induced by a morphism of Deligne–Mumford stacks

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`inducedEtaleGeometricMorphism` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers). The construction `f_u` of a geometric morphism from a covering-flat functor into a
sheaf topos is general category theory and is used as it is.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The geometric morphism `g_et : Sh(X'_et) ⟶ Sh(X_et)` of étale topoi induced by a morphism
`g : X' ⟶ X` of Deligne–Mumford stacks: `f_u` applied to the section-pair functor
`u_g : X_et ⥤ Sh(X'_et)`, which preserves binary products and pullbacks, sends covering sieves to
epimorphic coproduct comparisons and covers the terminal sheaf. -/
@[blueprint "def.stack_layer.users.relative_duality.geometric_morphism"]
def inducedEtaleGeometricMorphism {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    GeometricMorphism (etaleTopology X.toSchPseudofunctor)
      (etaleTopology X'.toSchPseudofunctor) := by
  let J := etaleTopology X'.toSchPseudofunctor
  letI : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  letI : HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts X hX
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor g hX hX') :=
    sectionPairFunctor_preservesBinaryProducts g hX hX'
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor g hX hX') :=
    sectionPairFunctor_preservesPullbacks g hX hX'
  letI : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      terminal.from ((sectionPairFunctor g hX hX').obj V)) :=
    sectionPair_globalCoproductEpi g hX hX'
  exact f_u (etaleTopology X.toSchPseudofunctor) J
    (sectionPairFunctor g hX hX')
    (by
      intro c S hS
      have := sectionPair_coveringSieve_epi g hX hX' c S hS
      let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
        Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hX hX').obj j.1)
          ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
      apply epi_of_epi_fac (f := reindex) (h := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
          (sectionPairFunctor g hX hX').map i.1.2))
      apply Sigma.hom_ext
      intro i
      simp [reindex])

end HodgeAtoms.Stack
