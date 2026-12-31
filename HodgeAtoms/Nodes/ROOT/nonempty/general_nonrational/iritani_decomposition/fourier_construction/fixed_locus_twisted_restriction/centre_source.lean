module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_central
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Read the central cycle on the stack of stable maps itself: the inverse of the
slice identification carries it to the virtual class of the ranked prestable theory,
with the cone witness on the standard projection to prestable curves. -/
theorem bigJFixed_centre_source (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {C : StackOver (Spec (CommRingCat.of ℂ))} (hC : IsSeparatedDMFiniteType C)
    (p : StackOver.Hom (stableMapDMRealization Y n β) C)
    (hp : IsProperMorphismDMStacks (stableMapDMRealization_dm Y n β) hC p)
    (ep : ∃ e : stableMapDMRealization Y n β = C, p = eqToHom (congrArg StackOver.toOver e)) :
    let W := stableMapDMRealization Y n β
    let hW := stableMapDMRealization_dm Y n β
    ∃ (A : PrestableTheory Y n β)
      (ho : ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj (.mk (op T))),
        A.base.str ((A.p.app (.mk (op T))).toFunctor.obj x) = W.str x)
      (s₁ s₀ : ℕ)
      (J : BehrendFantechiConeWitness (E := A.theory.pot) hW A.theory.hB_dim
        (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A.base) A.p ho) s₁ s₀)
      (e : StackOver.Hom C W) (he : IsProperMorphismDMStacks hC hW e)
      (hk : gwVirtualDimension Y n β = ((n : ℤ) - 3) + s₀ - s₁),
      e.left.IsFiberwiseEquiv ∧ p ≫ e = 𝟙 W.toOver ∧ e ≫ p = 𝟙 C.toOver ∧
      chowProperPushforward ℂ _ hC hW e he (rationalChowReindex hk
        (chowProperPushforward ℂ (gwVirtualDimension Y n β) hW hC p hp
          (virtualFundamentalClass Y n β (gwVirtualDimension Y n β)))) =
        behrendFantechiVirtualClass hW A.theory.hB_dim
          (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A.base) A.p ho) A.theory.pot J := by
  intro W hW
  obtain ⟨e, ep⟩ := ep
  subst C
  subst p
  obtain ⟨A,h,hD,r₁,r₀,J,hd,hv,_⟩ := bigJFixed_prestable_ranked Y n β
  have push := fun k : ℤ => (chowProperPushforward_id ℂ k hW).2
  have move (a b : ℤ) (hab : a = b) :
      rationalChowReindex hab (virtualFundamentalClass Y n β a) =
        virtualFundamentalClass Y n β b := by
    subst b
    exact rationalChowReindex_rfl _
  have h1 : chowProperPushforward ℂ (gwVirtualDimension Y n β) hW hW (𝟙 W.toOver)
      (dmStackProperIdentity W hW)
      (virtualFundamentalClass Y n β (gwVirtualDimension Y n β)) =
      virtualFundamentalClass Y n β (gwVirtualDimension Y n β) :=
    DFunLike.congr_fun (push _) _
  have h2 : chowProperPushforward ℂ (((n : ℤ) - 3) + (r₀ : ℤ) - r₁) hW hW (𝟙 W.toOver)
      (dmStackProperIdentity W hW)
      (rationalChowReindex hd (virtualFundamentalClass Y n β (gwVirtualDimension Y n β))) =
      rationalChowReindex hd (virtualFundamentalClass Y n β (gwVirtualDimension Y n β)) :=
    DFunLike.congr_fun (push _) _
  refine ⟨A,h,r₁,r₀,J,𝟙 W.toOver,dmStackProperIdentity W hW,hd,
    StackInGroupoids.Hom.isFiberwiseEquiv_id _,Category.comp_id _,Category.comp_id _,?_⟩
  exact (congrArg (fun z => chowProperPushforward ℂ (((n : ℤ) - 3) + (r₀ : ℤ) - r₁) hW hW
    (𝟙 W.toOver) (dmStackProperIdentity W hW) (rationalChowReindex hd z)) h1).trans
    (h2.trans ((move _ _ hd).trans hv))

end HodgeAtoms.Stack
