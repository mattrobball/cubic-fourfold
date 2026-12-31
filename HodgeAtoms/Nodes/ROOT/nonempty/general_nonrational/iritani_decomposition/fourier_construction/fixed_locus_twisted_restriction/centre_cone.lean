module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_central
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Transfer the ranked prestable theory and its cone to the actual degree
slice of the centre. The cycle identification includes the change of degree. -/
theorem bigJFixed_centre_cone (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {C : StackOver (Spec (CommRingCat.of ℂ))} (hC : IsSeparatedDMFiniteType C)
    (p : StackOver.Hom (stableMapDMRealization Y n β) C)
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm Y n β) hC p)
    (ep : ∃ e : stableMapDMRealization Y n β = C, p = eqToHom (congrArg StackOver.toOver e)) :
    ∃ (A : PrestableTheory Y n β) (hD : SmoothAlgebraicStackOfDimension A.base ((n : ℤ) - 3))
      (k : StackOver.Hom C A.base) (G : RelativePerfectObstructionTheory k.left hC.1 hD.1)
      (r₁ r₀ : ℕ) (J : BehrendFantechiConeWitness (E := G) hC hD k r₁ r₀),
      HEq k.left A.p ∧ HEq G A.theory.pot ∧
      gwVirtualDimension Y n β = ((n : ℤ) - 3) + (r₀ : ℤ) - r₁ ∧
      HEq (chowProperPushforward ℂ (gwVirtualDimension Y n β) (stableMapDMRealization_dm Y n β)
        hC p hp (virtualFundamentalClass Y n β (gwVirtualDimension Y n β)))
        (behrendFantechiVirtualClass hC hD k G J) := by
  obtain ⟨e, ep⟩ := ep
  subst C
  subst p
  obtain ⟨A,h,hD,r₁,r₀,J,hd,hv,_⟩ := bigJFixed_prestable_ranked Y n β
  refine ⟨A,hD,StackOver.Hom.mk' A.p h,A.theory.pot,r₁,r₀,J,HEq.rfl,HEq.rfl,hd,?_⟩
  have push := (chowProperPushforward_id ℂ (gwVirtualDimension Y n β) hC).2
  refine HEq.trans (heq_of_eq (DFunLike.congr_fun push _)) ?_
  have move (a b : ℤ) (hab : a = b) :
      HEq (virtualFundamentalClass Y n β a) (virtualFundamentalClass Y n β b) := by
    subst b
    rfl
  exact (move _ _ hd).trans (heq_of_eq hv)

end HodgeAtoms.Stack
