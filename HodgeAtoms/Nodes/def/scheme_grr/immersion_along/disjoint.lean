module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformation
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.PushforwardTwist

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks
open Stacks.Chow

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **`j_*G` restricts to zero along a morphism missing `j(P)`**: for a closed immersion
`j : P ⟶ W`, a finite locally free module `G` on `P`, and `k : V ⟶ W` whose image misses
that of `j`, the derived pullback of `j_*G[0]` along `k` is zero. The morphism `k` factors
through the open complement of `j(P)`, on which `j_*G[0]` vanishes. -/
theorem disjointBundleZero {W P V : Scheme.{u}} (j : P ⟶ W) [IsClosedImmersion j]
    (k : V ⟶ W) (G : P.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G]
    (hk : Disjoint (Set.range k.base) (Set.range j.base)) :
    IsZero ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      k.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor W.Modules 0).obj
        ((Scheme.Modules.pushforward j).obj G))) := by
  let U : W.Opens := ⟨(Set.range j.base)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hsupp : SheafOfModules.supp ((Scheme.Modules.pushforward j).obj G) ⊆
      Set.range j.base := by
    rw [Stacks.AlgebraicGeometry.supp_pushforward_of_isClosedImmersion]
    exact Set.image_subset_range _ _
  have hU : IsZero ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      U.ι.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor W.Modules 0).obj
        ((Scheme.Modules.pushforward j).obj G))) :=
    isZero_derivedPullback_ofRestrict_compl _ _ j.isClosedEmbedding.isClosed_range
      hsupp _ (Iso.refl _)
  exact isZero_derivedPullback_of_factors (IsOpenImmersion.lift_fac U.ι k (by
    rw [Scheme.Opens.range_ι]
    exact fun _ hx => Set.disjoint_left.1 hk hx)) hU

end HodgeAtoms.SchemeGRR
