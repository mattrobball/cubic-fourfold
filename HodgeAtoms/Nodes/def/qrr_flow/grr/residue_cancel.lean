module

public import StacksFrontier.AlgebraicGeometry.CartierConormal.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula
import StacksFrontier.AlgebraicGeometry.ConormalSequenceSplit.ShortExact
import StacksFrontier.AlgebraicGeometry.ConormalComparison.DefiningIdealConormalBridge
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.FirstChernBasic
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Duality.InvertibleTwistExt

public section
open CategoryTheory AlgebraicGeometry Stacks.SheafOfModules.Invertible

namespace HodgeAtoms

/-- Restrict the branch differential formula to the section. The ideal
restricts to the cotangent line, which cancels against the left side. -/
theorem qrrCoverResidue_cancel {B Z : Scheme.{0}} (g : B ⟶ Z)
    [SmoothOfRelativeDimension 1 g] (s : Z ⟶ B) [AlgebraicGeometry.IsClosedImmersion s]
    (hs : s ≫ g = 𝟙 Z) (L : B.Modules)
    (e : Nonempty (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials g ≅
      tensorProduct B.presheaf B.ringCatSheaf.property
        (Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom) L)) :
    Nonempty ((Scheme.Modules.pullback s).obj L ≅
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)) := by
  obtain ⟨e⟩ := e
  let I := Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom
  let D := Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials g
  let A := (Scheme.Modules.pullback s).obj D
  let M := (Scheme.Modules.pullback s).obj L
  have hiso : IsIso (Stacks.ConormalSequenceRight.conormalDifferential s g) :=
    Stacks.ConormalSequenceSplit.isIso_conormalDifferential_of_section g s hs
  let c : (Scheme.Modules.pullback s).obj I ≅ A :=
    (Stacks.CartierConormal.conormalSheafIsoPullbackSelf s).symm ≪≫
      (Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge s).symm ≪≫
      @asIso _ _ _ _ (Stacks.ConormalSequenceRight.conormalDifferential s g) hiso
  let f : A ≅ tensorProduct Z.presheaf Z.ringCatSheaf.property A M :=
    (Scheme.Modules.pullback s).mapIso e ≪≫ Stacks.Chow.pullbackTensorIso s I L ≪≫
      tensorProductIso Z.presheaf Z.ringCatSheaf.property c (Iso.refl M)
  have := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials g 1
  have := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback s D 1
  have := Stacks.Chow.GenuineChern.isInvertible_of_rank_one A
  let T := tensorPower Z.presheaf Z.ringCatSheaf.property A (-1)
  let i := inverseTensorSelfIso Z.presheaf Z.ringCatSheaf.property A
  exact ⟨(tensorProductLeftUnitor Z.presheaf Z.ringCatSheaf.property M).symm ≪≫
    tensorProductIso Z.presheaf Z.ringCatSheaf.property i.symm (Iso.refl M) ≪≫
    tensorProductAssociator Z.presheaf Z.ringCatSheaf.property T A M ≪≫
    tensorProductIso Z.presheaf Z.ringCatSheaf.property (Iso.refl T) f.symm ≪≫ i⟩

end HodgeAtoms
