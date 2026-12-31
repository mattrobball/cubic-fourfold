module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component_public.MasterGeometricSectionData

public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable {S : Scheme} {X : Over S} {I : X.left.IdealSheafData}
  {model : (Σ T : Grp (Over S), ModObj T.X Pline[S])}
  (geometry : degenerationGeometry X I model)

/-- For a positive cocharacter the maximal component is the infinity component. -/
theorem masterMaximalComponent_of_pos {t : ℤ} (ht : 0 < t) :
    masterMaximalComponent geometry t = ⟨X, geometry.infinityComponent⟩ :=
  if_pos ht

/-- For the zero cocharacter the maximal component is the whole master blowup. -/
theorem masterMaximalComponent_zero :
    masterMaximalComponent geometry 0 = ⟨masterBlowup X I, 𝟙 _⟩ :=
  (if_neg (lt_irrefl 0)).trans (if_pos rfl)

/-- For a negative cocharacter the maximal component is the strict transform. -/
theorem masterMaximalComponent_of_neg {t : ℤ} (ht : t < 0) :
    masterMaximalComponent geometry t = ⟨Bl[X,I], geometry.special⟩ :=
  (if_neg ht.not_gt).trans (if_neg ht.ne)

end HodgeAtoms
