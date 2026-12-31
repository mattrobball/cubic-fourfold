module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms



section InvariantSections

variable {X Y : Scheme}



end InvariantSections



/-- The semistable open for a selected twist of the chamber. -/
def RelativeGitChamber.semistableLocus
    {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    {p : Over.mk x ⟶ Over.mk y} (c : RelativeGitChamber x y p)
    (r : ℤ) (hr : r ∈ c.twists) : X.Opens :=
  chamberSemistableLocus p.left c.lineBundle (c.invariantGradedAlgebra r hr)
    (fun W d s => c.sectionMap r hr W d s)

end HodgeAtoms
