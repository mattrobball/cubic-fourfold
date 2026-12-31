module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps_inverse
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Veronese
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory DirectSum TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra

namespace HodgeAtoms

/-- On the affine chart, the Veronese isomorphism comes from the graded sections
comparison and the absolute Veronese isomorphism. -/
@[blueprint "relative_proj_veronese_chart"]
noncomputable def relativeProjVeroneseChartIso {X : Scheme} (A : GradedQuasicoherentAlgebra X)
    (d : ℕ) [NeZero d] (U : X.AffineZariskiSite) :
    (veroneseGradedAlgebra A d).obj.relativeProjFunctor.obj U ≅
      A.obj.relativeProjFunctor.obj U := by
  let 𝒜 := A.obj.gradedSectionsGrading U.toOpens
  let maps := veroneseSectionMaps A d
  let h := veroneseSectionMaps_inverse A d U.toOpens
  let sectionsIso := @Proj.mapIso _ _ _ _ _ _ _ _ _ _
    (veroneseGrading 𝒜 d) ((veroneseGradedAlgebra A d).obj.gradedSectionsGrading U.toOpens)
    (instGradedAlgebraVeroneseGrading 𝒜 d) inferInstance
    (maps.2 U.toOpens) (maps.1 U.toOpens) h.1 h.2
  exact sectionsIso ≪≫ Proj.veroneseIso 𝒜 d

end HodgeAtoms
