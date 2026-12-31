module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

/-- The dual of the native relative cotangent bundle has the same rank as the cotangent bundle.
This is the rank fact needed to pass the actual algebraic tangent bundle to the existing
fixed-rank vector-bundle Chern class. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.numerical_tangent_first_chern_degree.actual_tangent_cotangent_dual_rank"]
theorem actualTangentCotangentDualRank
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [Y.left.Over (Spec ↧ℂ)]
    [Smooth (Y.left ↘ Spec ↧ℂ)]
    [SmoothOfRelativeDimension d (Y.left ↘ Spec ↧ℂ)] :
    ∀ x : Y.left,
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.left)).rank x = d := by
  intro x
  let E := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.left
  have hE := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply
    ℂ d x
  have hDual : E.dual.rank x = E.rank x := by
    obtain ⟨U, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
    let e : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) σ.I ≅ E.obj.over U := {
      hom := σ.π
      inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
      hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
      inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
    let _ : MonoidalCategory (SheafOfModules (Y.left.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.left.sheaf.over U)
    let _ : MonoidalClosed (SheafOfModules (Y.left.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (Y.left.sheaf.over U)
    let h : E.dual.obj.over U ≅ SheafOfModules.free
        (R := Y.left.ringCatSheaf.over U) σ.I :=
      (SheafOfModules.overDualIso Y.left.sheaf U E.obj) ≪≫
        ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
          (SheafOfModules.unit (Y.left.ringCatSheaf.over U)) ≪≫
        TauCeti.SheafOfModules.dualFreeIso (R := Y.left.sheaf.over U) σ.I
    let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
      (SheafOfModules.free.generatingSections (R := Y.left.ringCatSheaf.over U) σ.I)
    have hτ : IsIso τ.π :=
      SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
    have hτI : Finite τ.I := by
      rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      infer_instance
    rw [E.dual.rank_apply_eq_natCard hx τ, E.rank_apply_eq_natCard hx σ,
      SheafOfModules.GeneratingSections.equivOfIso_apply_I,
      SheafOfModules.free.generatingSections_I]
  exact hDual.trans hE


end HodgeAtoms
