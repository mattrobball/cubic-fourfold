module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/-- On a scheme smooth of relative dimension 2 over `Spec R`, the canonical sheaf is invertible. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonical_sheaf_invertible_over_field"]
theorem HodgeAtoms.canonicalSheaf_isInvertible
    {R : Type u} [CommRing R]
    (Y : Over (Spec (CommRingCat.of R)))
    [SmoothOfRelativeDimension 2 Y.hom] :
    TauCeti.SheafOfModules.IsInvertible (R := Y.left.ringCatSheaf)
      (HodgeAtoms.canonicalSheaf Y 2) := by
  let _ : Y.left.Over (Spec (CommRingCat.of R)) := ⟨Y.hom⟩
  have hSmooth : SmoothOfRelativeDimension 2 (Y.left ↘ Spec (CommRingCat.of R)) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 Y.hom)
  have hSmooth2 : Smooth (Y.left ↘ Spec (CommRingCat.of R)) :=
    SmoothOfRelativeDimension.smooth 2 (Y.left ↘ Spec (CommRingCat.of R))
  have h : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower Y.left 2).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials
          R Y.left)).obj := by
    apply (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr
    intro x
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_exteriorPower_apply,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply R 2,
      Nat.choose_self]
  rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj] at h
  exact h
