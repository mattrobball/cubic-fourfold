module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StacksFrontier.AlgebraicGeometry.ConormalSequenceSplit.ShortExact
public import StacksFrontier.AlgebraicGeometry.ConormalComparison.DefiningIdealConormalBridge
public import StacksFrontier.AlgebraicGeometry.CartierConormal.Basic
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms

universe u

/-- For a closed immersion `x : S ⟶ C`, the pullback along `x` of the ideal sheaf of `x` is
canonically the conormal sheaf `J/J²` of `x`. -/
theorem pullback_idealSheaf_iso_conormalSheaf {S C : Scheme.{u}} (x : S ⟶ C)
    [IsClosedImmersion x] :
    Nonempty ((Scheme.Modules.pullback x).obj
      (Stacks.ClosedImmersion.idealSheaf x.toLRSHom.toShHom) ≅
      Stacks.Conormal.conormalSheaf x) :=
  ⟨(Stacks.CartierConormal.conormalSheafIsoPullbackSelf x).symm⟩

/-- For a section `x` of `π : C ⟶ S`, the conormal sheaf `J/J²` of the section is canonically
the marked-section relative cotangent line `x^* Ω[C/S]`. -/
theorem conormalSheaf_iso_markedSectionCotangentLine {S C : Scheme.{u}} (π : C ⟶ S)
    (x : S ⟶ C) [IsImmersion x] (hx : x ≫ π = 𝟙 S) :
    Nonempty (Stacks.Conormal.conormalSheaf x ≅ gwMarkedSectionCotangentLine π x) := by
  have : IsIso (Stacks.ConormalSequenceRight.conormalDifferential x π) :=
    Stacks.ConormalSequenceSplit.isIso_conormalDifferential_of_section π x hx
  refine ⟨(Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge x).symm ≪≫
    asIso (Stacks.ConormalSequenceRight.conormalDifferential x π) ≪≫
    (Scheme.Modules.pullback x).mapIso
      (HodgeAtoms.Stack.gwCotangentΩIsoRelativeDifferentials π).symm ≪≫
    eqToIso (HodgeAtoms.Stack.gwMarkedSectionCotangentLine_eq_pullback π x).symm⟩

/-- For a section `x` of `π : C ⟶ S`, the pullback along `x` of the ideal sheaf of `x` is
canonically the marked-section relative cotangent line `x^* Ω[C/S]`. -/
theorem pullback_idealSheaf_iso_markedSectionCotangentLine {S C : Scheme.{u}} (π : C ⟶ S)
    (x : S ⟶ C) [IsImmersion x] (hx : x ≫ π = 𝟙 S) :
    Nonempty ((Scheme.Modules.pullback x).obj
      (Stacks.ClosedImmersion.idealSheaf x.toLRSHom.toShHom) ≅
      gwMarkedSectionCotangentLine π x) := by
  obtain ⟨e⟩ := conormalSheaf_iso_markedSectionCotangentLine π x hx
  exact ⟨(Stacks.CartierConormal.conormalSheafIsoPullbackSelf x).symm ≪≫ e⟩

end HodgeAtoms
