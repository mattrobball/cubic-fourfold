module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import StacksFrontier.Topology.Sheaves.Modules.Differentials
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AffineSections

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Let `α` be the structure map from the pullback of `O_S` to `O_P`, and let `Ω` be the
module sheafification of the presheaf of relative differentials defined by `α.hom`. For a smooth
morphism of relative dimension `d`, the pullback of `Ω` to any scheme over `P` is locally free of
rank `d`. -/
@[blueprint "relative_cotangent_pullback_frames"]
theorem relativeCotangentPullback_frames
    {S P W : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    [SmoothOfRelativeDimension d p] :
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    ∃ (I : Type u) (U : I → W.Opens),
      (Opens.grothendieckTopology W).CoversTop U ∧
        ∀ j, Nonempty
          (SheafOfModules.free (R := W.ringCatSheaf.over (U j)) (ULift.{u} (Fin d)) ≅
            ((Scheme.Modules.pullback i).obj Ω).over (U j)) := by
  let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      S.sheaf P.sheaf).symm ⟨p.c⟩
  let Ω : P.Modules :=
    (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  have hΩ : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p) d :=
    Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_relativeDifferentials d p
  have eΩ : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p ≅ Ω :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise α
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank Ω d :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso eΩ hΩ
  have hpull := Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback i Ω d
  obtain ⟨q, hq, hr⟩ := hpull.exists_isFiniteLocallyFreeOfRankData
  refine ⟨q.I, q.X, q.coversTop, fun j => ?_⟩
  exact ⟨(SheafOfModules.freeFunctor.mapIso
    (((hr j).some).trans Equiv.ulift.symm).toIso).symm ≪≫
    @asIso _ _ _ _ (q.generators j).π (hq.isIso j)⟩

end HodgeAtoms
