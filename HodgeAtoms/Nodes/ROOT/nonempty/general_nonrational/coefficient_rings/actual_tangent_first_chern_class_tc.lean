module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

/-- The actual tangent first Chern class of `V`, obtained from the existing first Chern class of
the determinant of the dual native relative cotangent sheaf, then mapped through the existing
integral-to-complex class and regular-coefficient comparison into the native TC endpoint. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.actual_tangent_first_chern_class_tc"]
noncomputable def actualTangentFirstChernClassTC
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d V.structureMap] :=
  let Y := V.over
  letI : Y.left.Over (Spec ↧ℂ) := ⟨Y.hom⟩
  letI : Smooth (Y.left ↘ Spec ↧ℂ) := by
    change Smooth V.structureMap
    infer_instance
  letI : SmoothOfRelativeDimension d (Y.left ↘ Spec ↧ℂ) := by
    change SmoothOfRelativeDimension d V.structureMap
    infer_instance
  let cotangent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.left
  let tangent := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual cotangent
  have hTangentRank (x : Y.left) : tangent.rank x = d := by
    have hCotangentRank :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply
        ℂ d x
    have hDualRank : cotangent.dual.rank x = cotangent.rank x := by
      obtain ⟨U, hx, σ, hσ, hI⟩ := cotangent.exists_generatingSections x
      let e : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) σ.I ≅
          cotangent.obj.over U := {
        hom := σ.π
        inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
        hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
        inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
      let _ : MonoidalCategory (SheafOfModules (Y.left.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (Y.left.sheaf.over U)
      let _ : MonoidalClosed (SheafOfModules (Y.left.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalClosed (Y.left.sheaf.over U)
      let h : cotangent.dual.obj.over U ≅
          SheafOfModules.free (R := Y.left.ringCatSheaf.over U) σ.I :=
        (SheafOfModules.overDualIso Y.left.sheaf U cotangent.obj) ≪≫
          ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
            (SheafOfModules.unit (Y.left.ringCatSheaf.over U)) ≪≫
          TauCeti.SheafOfModules.dualFreeIso (R := Y.left.sheaf.over U) σ.I
      let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
        (SheafOfModules.free.generatingSections
          (R := Y.left.ringCatSheaf.over U) σ.I)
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
    exact Eq.trans hDualRank hCotangentRank
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left d :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      tangent d).2 hTangentRank⟩
  letI : SecondCountableTopology (ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology Y
  (HomologicalComplex.homologyMapIso
    (singularCochainULiftIso ℂ V.analytification).1 2).inv
      (complexIntegralClass V.analytification 2
        (algebraicVectorBundleFirstChernClass Y d d E))

end HodgeAtoms
