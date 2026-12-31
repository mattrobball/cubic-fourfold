module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationChernVertex
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseWhitney

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- Tor-independent base change of the pushforward of a finite locally free module:
for a cartesian square with `i` a closed immersion and `Z`, `X'` Tor independent over
`X`, the derived pullback along `f` of `i_*G[0]` is `i'_*(g^*G)[0]`, for a finite
locally free module `G` on `Z`. This is the bundle form of
`Stacks.Chow.derivedPullbackSinglePushforwardUnitIsoOfTorIndependent`. -/
theorem torIndependentBundleIso {Z' X' Z X : Scheme.{u}}
    {i' : Z' ⟶ X'} {g : Z' ⟶ Z} {f : X' ⟶ X} {i : Z ⟶ X} (sq : IsPullback i' g f i)
    [IsClosedImmersion i] (h : AlgebraicGeometry.TorIndependent i f) (G : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G] :
    Nonempty
      ((Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          f.toLRSHom.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          ((Scheme.Modules.pushforward i).obj G)) ≅
      (DerivedCategory.singleFunctor X'.Modules 0).obj
        ((Scheme.Modules.pushforward i').obj ((Scheme.Modules.pullback g).obj G))) := by
  haveI : IsClosedImmersion i' := MorphismProperty.of_isPullback sq.flip inferInstance
  have hiso := AlgebraicGeometry.derivedBaseChangeIsoOfTorIndependent sq inferInstance h
    ((DerivedCategory.singleFunctor Z.Modules 0).obj G)
  exact ⟨(Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        f.toLRSHom.toShHom).mapIso
      (Stacks.Thickenings.derivedPushforwardSingleIso i.toLRSHom.toShHom
        i.isClosedEmbedding _).symm ≪≫
    @asIso _ _ _ _ _ hiso ≪≫
    (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
        i'.toLRSHom.toShHom).mapIso
      (Stacks.Chow.derivedPullbackSingleIsoOfIsFiniteLocallyFree g G) ≪≫
    Stacks.Thickenings.derivedPushforwardSingleIso i'.toLRSHom.toShHom
      i'.isClosedEmbedding _⟩

end HodgeAtoms.SchemeGRR
