module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Analytification.GAGA.ProjectiveGAGA3
public import Oka.AnalyticSpace.Coherent
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Locality
public import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality

public section

open CategoryTheory

namespace HodgeAtoms

/-- A TauCeti-invertible sheaf of modules on the analytification of a projective
scheme locally of finite type over `ℂ` is the analytification of a coherent
algebraic sheaf of modules. -/
@[blueprint "invertible_analytic_coherent_algebraizes"]
theorem exists_isCoherent_analytificationModules_iso_of_isInvertible
    (T : ComplexAnalytic.SchemeLFTℂ.{0}) (hT : ComplexAnalytic.IsProjectiveℂ T)
    (M : SheafOfModules (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf)
    [TauCeti.SheafOfModules.IsInvertible M] :
    ∃ F : SheafOfModules T.obj.left.toLocallyRingedSpace.ringSheaf,
      SheafOfModules.IsCoherent F ∧
        Nonempty ((ComplexAnalytic.analytificationModules T).obj F ≅ M) := by
  have hMcoh : SheafOfModules.IsCoherent M := by
    let atlas := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
    have hoverFreeCoherent : ∀ i : atlas.I,
        SheafOfModules.IsCoherent (M.over (atlas.X i)) := by
      intro i
      haveI hfree : SheafOfModules.IsCoherent
          (SheafOfModules.free (R :=
            (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf) PUnit) :=
        ComplexAnalytic.AnalyticSpace.isCoherent_free
          (ComplexAnalytic.analytification.obj T) PUnit
      haveI hrestr : SheafOfModules.IsCoherent
          ((SheafOfModules.free (R :=
            (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf)
              PUnit).over (atlas.X i)) :=
        SheafOfModules.IsCoherent.over _ _
      haveI hfreeOver : SheafOfModules.IsCoherent
          (SheafOfModules.free (R :=
            ((ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.ringSheaf).over
              (atlas.X i)) PUnit) :=
        SheafOfModules.IsCoherent.of_iso (SheafOfModules.overFreeIso PUnit (atlas.X i)).symm
      exact SheafOfModules.IsCoherent.of_iso (atlas.iso i)
    haveI := hoverFreeCoherent
    exact SheafOfModules.IsCoherent.of_coversTop M atlas.X atlas.coversTop
  exact ComplexAnalytic.gaga₃ T hT M hMcoh

end HodgeAtoms
