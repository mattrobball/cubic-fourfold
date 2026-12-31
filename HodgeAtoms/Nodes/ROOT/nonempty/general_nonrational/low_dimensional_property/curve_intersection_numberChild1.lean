module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open CategoryTheory AlgebraicGeometry

/-- The determinant sheaf of the actual sheaf of relative Kähler differentials is
invertible on a smooth relative-dimension-two complex surface. The determinant sheaf
is the sheafification of the second exterior power, so this is the canonical sheaf
`ω_S = Ω²_{S/ℂ}` on its native carrier. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.child1"]
theorem HodgeAtoms.canonicalSurfaceDifferentials_determinant_invertible
    (V : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 V.structureMap] :
    TauCeti.SheafOfModules.IsInvertible (R := V.scheme.ringCatSheaf)
      (((SheafOfModules.exteriorPower V.scheme.sheaf 2).obj (letI : (V.scheme).Over (Spec (CommRingCat.of ℂ)) := ⟨V.structureMap⟩; (V.scheme).relativeDifferentials ℂ))) := by
  let _ : (V.scheme).Over (Spec (CommRingCat.of ℂ)) := ⟨V.structureMap⟩
  have : SmoothOfRelativeDimension 2 (V.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    ‹SmoothOfRelativeDimension 2 V.structureMap›
  have := SmoothOfRelativeDimension.smooth 2 (V.scheme ↘ Spec (CommRingCat.of ℂ))
  have h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V.scheme
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower V.scheme 2).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials
          ℂ V.scheme)).obj :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr
      fun x ↦ by
        rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ 2,
          Nat.choose_self]
  rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj] at h
  exact h
