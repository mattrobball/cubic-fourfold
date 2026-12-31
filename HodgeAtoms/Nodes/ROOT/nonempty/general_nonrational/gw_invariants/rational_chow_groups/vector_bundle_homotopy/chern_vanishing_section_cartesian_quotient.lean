module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.dm_stack_nowhere_vanishing_section
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_section_etale_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing_section_cartesian_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nowhere-vanishing section of a bundle of rank at least one is a split subbundle on the small
étale site: quotienting by the trivial line subbundle it spans gives a Cartesian bundle `Q` of
rank one less and a short exact sequence `𝒪_Y → F → Q` on the étale site. -/
@[blueprint "chern_vanishing_section_cartesian_quotient"]
theorem chernVanishingSectionCartesianQuotient
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hlf : (stackFiniteLocallyFree_toEtale F).IsLocallyFree)
    (ξ : (stackFiniteLocallyFree_toEtale F).sections)
    (hξ : IsNowhereVanishing ⟨Y, hY⟩ ⟨stackFiniteLocallyFree_toEtale F, hlf⟩ ξ)
    (hr : 1 ≤ r) :
    ∃ (Q : StackFiniteLocallyFreeModule Y.X)
      (hQ : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (Q.pullback x).rank t = r - 1)
      (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit Y.X) ⟶
        stackFiniteLocallyFree_toEtale F)
      (g : stackFiniteLocallyFree_toEtale F ⟶ stackFiniteLocallyFree_toEtale Q)
      (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨G, f, g, w, _hfξ, hw, hchart⟩ :=
    chernVanishingSectionEtaleQuotient Y hY F r hF hlf ξ hξ hr
  exact chernVanishingSectionCartesianLift Y hY F r hF hlf ξ hξ hr G f g w hw hchart

end HodgeAtoms.Stack
