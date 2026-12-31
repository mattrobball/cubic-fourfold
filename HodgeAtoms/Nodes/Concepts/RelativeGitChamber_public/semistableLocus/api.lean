module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.semistableLocus
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The semistable locus of a twist is the union of the nonvanishing loci of the invariant
sections of positive degree. -/
theorem RelativeGitChamber.semistableLocus_eq_iSup {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y} (c : RelativeGitChamber x y p) (r : ℤ) (hr : r ∈ c.twists) :
    c.semistableLocus r hr =
      ⨆ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d)
        (s : (c.invariantGradedAlgebra r hr).obj.gradedSectionsGrading W.1 d),
        (letI := isInvertible_lineBundleTensorPow c.lineBundle d
         (TauCeti.tensorPow c.lineBundle.obj d).nonvanishingLocus (c.sectionMap r hr W d s)) :=
  chamberSemistableLocus_eq_iSup _ _ _ _

end HodgeAtoms
