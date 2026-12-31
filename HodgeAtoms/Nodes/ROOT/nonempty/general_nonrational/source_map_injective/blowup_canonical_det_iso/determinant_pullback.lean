module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

/-- The determinant of the pullback of a finite locally free sheaf of constant rank `d` is the
pullback of its determinant. -/
theorem determinant_pullback_iso {X Y : Scheme.{u}} (f : X ⟶ Y) {d : ℕ}
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y d) :
    Nonempty
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant Y d).obj E) ≅
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E)) :=
  ⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDeterminantIso f d).app E⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
