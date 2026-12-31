module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.immersion_along.tor_bundle
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The pullback of the deformation of a bundle to the affine chart is the pullback of its
pushforward**: for `f : X ⟶ S`, a closed immersion `i : Z ⟶ X` and a finite locally free
module `G` on `Z`, the derived pullback to `b⁻¹(𝐀¹_X)` of `i'_*(g^*G)[0]`, where `i'` is
`lineToBlowupAtInfinity` and `g` is `𝐏¹_Z ⟶ Z`, is isomorphic to the derived pullback of
`i_*G[0]` along `b⁻¹(𝐀¹_X) ⟶ X`. Both are the pushforward of `g^*G` by
`𝐏¹_Z ×_W b⁻¹(𝐀¹_X) ⟶ b⁻¹(𝐀¹_X)`: the first by Tor-independent base change along the open
chart, the second by Tor-independent base change along the cartesian square over `i`. -/
theorem affineChartBundleIso {X S Z : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G] :
    Nonempty
      ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          (pullback.fst (blowupAtInfinityToProjectiveLineProduct i.ker f)
            (projectiveLineAffineChart f)).toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor _ 0).obj ((Scheme.Modules.pushforward
          (lineToBlowupAtInfinity i.ker)).obj
          ((Scheme.Modules.pullback ((relativeProjectiveLine i.ker.subscheme ↘
            i.ker.subscheme) ≫ inv i.toImage)).obj G))) ≅
      (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          (pullback.fst (blowupAtInfinityToProjectiveLineProduct i.ker f)
              (projectiveLineAffineChart f) ≫
            modificationProjection f
              (blowupAtInfinityToProjectiveLineProduct i.ker f)).toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          ((Scheme.Modules.pushforward i).obj G))) := by
  have htor1 : Stacks.AlgebraicGeometry.TorIndependent (lineToBlowupAtInfinity i.ker)
      (pullback.fst (blowupAtInfinityToProjectiveLineProduct i.ker f)
        (projectiveLineAffineChart f)) :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_right _ _
  have h1 := torIndependentBundleIso
    (IsPullback.of_hasPullback (lineToBlowupAtInfinity i.ker)
      (pullback.fst (blowupAtInfinityToProjectiveLineProduct i.ker f)
        (projectiveLineAffineChart f))).flip
    htor1
    ((Scheme.Modules.pullback ((relativeProjectiveLine i.ker.subscheme ↘
      i.ker.subscheme) ≫ inv i.toImage)).obj G)
  haveI : Flat (pullback.fst (blowupAtInfinityToProjectiveLineProduct i.ker f)
      (projectiveLineAffineChart f) ≫
    modificationProjection f (blowupAtInfinityToProjectiveLineProduct i.ker f)) :=
    flat_affineChartRestriction_blowupAtInfinity f i
  have htor2 : Stacks.AlgebraicGeometry.TorIndependent i
      (pullback.fst (blowupAtInfinityToProjectiveLineProduct i.ker f)
          (projectiveLineAffineChart f) ≫
        modificationProjection f
          (blowupAtInfinityToProjectiveLineProduct i.ker f)) :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_right _ _
  have h2 := torIndependentBundleIso
    (isPullback_lineToBlowupAtInfinity_affineChart f i).flip htor2 G
  refine ⟨h1.some ≪≫ ?_ ≪≫ h2.some.symm⟩
  exact (DerivedCategory.singleFunctor _ 0).mapIso
    ((Scheme.Modules.pushforward _).mapIso
      ((Scheme.Modules.pullbackComp _ _).app G))

end HodgeAtoms.SchemeGRR
