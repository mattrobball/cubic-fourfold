module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.affine_rank.api

public section
namespace HodgeAtoms
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Stack.EtaleDiffLF

set_option backward.isDefEq.respectTransparency false in
/-- The small étale target differentials have the relative dimension as
their rank, in the coefficient convention of the marked obstruction theory. -/
theorem bigJFixed_target_rank
    {Y B : Scheme.{0}} (p : Y ⟶ B) (r : ℕ) [SmoothOfRelativeDimension r p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B)) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison (schemeStack Y)).inv).obj Ω) r := by
  intro φ Ω
  exact bigJFixed_affine_rank hY Ω r (exists_affine_free_rank_etale_differentials p r)

end HodgeAtoms
