module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The actual tangent first-Chern degree on effective numerical curve classes: evaluate the
existing degree on the numerical quotient at the class of the canonical determinant of the
dual native relative cotangent sheaf on the same `V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.numerical_tangent_first_chern_degree"]
noncomputable def numericalTangentFirstChernDegree
    {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] :
    effectiveNumericalCurveClasses (X ↘ Spec (.of k)) →+ ℤ := by
  letI : Smooth (X ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let cotangent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials k X
  let tangent := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual cotangent
  have hTangentRank (x : X) : tangent.rank x = d := by
    have hCotangentRank :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply
        k d x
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
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X d :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      tangent d).2 hTangentRank⟩
  let determinant :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj E
  refine
    { toFun := fun β => degreeOnNumericalQuotient (X ↘ Spec (.of k)) determinant β.1
      map_zero' := ?_
      map_add' := ?_ }
  · exact map_zero (degreeOnNumericalQuotient (X ↘ Spec (.of k)) determinant)
  · intro β γ
    exact map_add (degreeOnNumericalQuotient (X ↘ Spec (.of k)) determinant) β.1 γ.1

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
