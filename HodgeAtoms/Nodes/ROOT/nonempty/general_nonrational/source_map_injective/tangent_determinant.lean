module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

/-- The determinant of the dual of the relative cotangent sheaf for a scheme smooth of
relative dimension `dimX` over the spectrum of a commutative ring `R`. -/
@[blueprint "tangent_determinant"]
noncomputable def tangentDeterminant
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (dimX : ℕ)
    [SmoothOfRelativeDimension dimX (X ↘ Spec (.of R))] :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X := by
  letI : Smooth (X ↘ Spec (.of R)) :=
    SmoothOfRelativeDimension.smooth dimX (X ↘ Spec (.of R))
  let cotangent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials R X
  let tangent := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual cotangent
  have hTangentRank (x : X) : tangent.rank x = dimX := by
    have hCotangentRank :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply
        R dimX x
    have hDualRank : cotangent.dual.rank x = cotangent.rank x := by
      obtain ⟨U, hx, σ, hσ, hI⟩ := cotangent.exists_generatingSections x
      let e : SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I ≅
          cotangent.obj.over U := {
        hom := σ.π
        inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
        hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
        inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
      let _ : MonoidalCategory (SheafOfModules (X.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over U)
      let _ : MonoidalClosed (SheafOfModules (X.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalClosed (X.sheaf.over U)
      let h : cotangent.dual.obj.over U ≅
          SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I :=
        (SheafOfModules.overDualIso X.sheaf U cotangent.obj) ≪≫
          ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
            (SheafOfModules.unit (X.ringCatSheaf.over U)) ≪≫
          TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf.over U) σ.I
      let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
        (SheafOfModules.free.generatingSections
          (R := X.ringCatSheaf.over U) σ.I)
      have hτ : IsIso τ.π :=
        SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
      have hτI : Finite τ.I := by
        rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
          SheafOfModules.free.generatingSections_I]
        infer_instance
      rw [cotangent.dual.rank_apply_eq_natCard hx τ,
        cotangent.rank_apply_eq_natCard hx σ,
        SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
    simpa [cotangent] using Eq.trans hDualRank hCotangentRank
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X dimX :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      tangent dimX).2 hTangentRank⟩
  exact (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X dimX).obj E

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
