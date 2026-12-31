module

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.CriteriaQuasiCompact
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.WhitneyHomotopy
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.MayerVietorisTorDimension
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.ThickeningQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Perfect.BoundedLocallyFreeComplexes.QcohPresentation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The pushforward of a finite locally free module by a perfect closed immersion into a
compact scheme locally of finite type over a Chow situation has defined Chern classes:
the module in degree zero is perfect, its derived pushforward by the perfect proper
closed immersion is perfect (Stacks 0B6G), that derived pushforward is the underived
pushforward in degree zero, and a perfect object on a compact scheme has defined
Chern classes by Stacks 0GUE clause (4). -/
theorem pushforwardBundleDefined (C : ChowSituation.{u}) {Z X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] [CompactSpace X] (i : Z ⟶ X) [IsClosedImmersion i]
    [Stacks.AlgebraicGeometry.Perfect i] (G : Z.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G] :
    HasDefinedChernClasses ((DerivedCategory.singleFunctor X.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj G)) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : IsProper i := inferInstance
  have hG : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj G) :=
    Stacks.Chow.isPerfect_of_iso_singleFunctor G (Iso.refl _)
  have hpush : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((Stacks.AlgebraicGeometry.derivedPushforwardModules i).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj G)) :=
    Stacks.AlgebraicGeometry.PerfectProperDirectImage.isPerfect_derivedPushforward_of_isPerfect
      i _ hG
  have e : (Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
        i.toLRSHom.toShHom).obj ((DerivedCategory.singleFunctor Z.Modules 0).obj G) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj G) :=
    Stacks.Thickenings.derivedPushforwardSingleIso i.toLRSHom.toShHom
      i.isClosedEmbedding G
  have htarget : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        ((Scheme.Modules.pushforward i).obj G)) :=
    Stacks.Perfect.BoundedLocallyFreeComplexes.isPerfect_of_iso e hpush
  exact Stacks.Chow.hasDefinedChernClasses_of_compactSpace C sX _ htarget

end HodgeAtoms.SchemeGRR
