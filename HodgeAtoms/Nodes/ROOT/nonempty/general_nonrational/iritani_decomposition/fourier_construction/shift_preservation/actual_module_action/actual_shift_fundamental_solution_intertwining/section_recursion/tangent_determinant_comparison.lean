module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.DeRham.DeRhamFormsToRelative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry MonoidalClosed
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
namespace HodgeAtoms

/-- Choose a tangent bundle compatible with the Stacks cotangent sheaf,
its fixed-rank determinant and the exterior power of the dual of ordinary differentials. -/
theorem seidelTangentDeterminantComparison (R : Type) [CommRing R] (Y : Scheme.{0})
    [Y.Over (Spec (.of R))] (n : ℕ)
    [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))] :
    ∃ T : FiniteLocallyFreeSheaf.FixedRank Y n,
      Nonempty (T.obj.dual.obj ≅ Stacks.Smooth.cotangentSheaf (Y ↘ Spec (.of R))) ∧
      tangentDeterminant (R := R) (X := Y) n = (FiniteLocallyFreeSheaf.determinant Y n).obj T ∧
      Nonempty (((FiniteLocallyFreeSheaf.determinant Y n).obj T).obj ≅
        (SheafOfModules.exteriorPower Y.sheaf n).obj
          ((ihom (Y.relativeDifferentials R)).obj (SheafOfModules.unit Y.ringCatSheaf))) := by
  have : Smooth (Y ↘ Spec (.of R)) := SmoothOfRelativeDimension.smooth n _
  obtain ⟨T, hT, hd⟩ := exists_tangentDeterminant_eq R Y n
  obtain ⟨e, -⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials Y
    (Y ↘ Spec (.of R)) rfl
  let Ω := FiniteLocallyFreeSheaf.relativeDifferentials R Y
  refine ⟨T, ?_, hd, ?_⟩
  · rw [hT]
    exact ⟨((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso Ω)).symm ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R Y) ≪≫ e.symm ≪≫
      (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
        (Stacks.AlgebraicGeometry.inverseImageStructureMap (Y ↘ Spec (.of R)))).symm ≪≫
      Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso _⟩
  · rw [FiniteLocallyFreeSheaf.determinant_obj_obj, hT, FiniteLocallyFreeSheaf.dual_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact ⟨Iso.refl _⟩

end HodgeAtoms
