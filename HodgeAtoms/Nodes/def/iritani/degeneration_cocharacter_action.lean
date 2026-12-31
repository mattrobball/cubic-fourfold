module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».iritani.cocharacter_action_public.cocharacterAction

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The action of the standard rank-one torus on the master blowup `Bl[X ⊗ Pline[S], C[X,I]]`
induced by transporting `geometry.action` along the standard-scaling isomorphism and restricting
along the integer cocharacter `u ↦ u^t`. -/
@[instance_reducible, blueprint "degeneration_cocharacter_action"]
noncomputable def degenerationCocharacterAction {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData}
    {model : (Σ T : Grp (Over S), ModObj T.X Pline[S])}
    (geometry : degenerationGeometry X I model) (t : ℤ) :
    ModObj (standardProjectiveLineScalingAction S).1.X W[X,I] :=
  let e : model.1 ≅ (standardProjectiveLineScalingAction S).1 :=
    geometry.scaling_standard.1
  let eX : model.1.X ≅ (standardProjectiveLineScalingAction S).1.X :=
    (Grp.forget (Over S)).mapIso e
  letI : IsMonHom eX.hom := show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj model.1.X W[X,I] := geometry.action
  cocharacterAction (ModObj.ofIso eX (Iso.refl _)) t

end HodgeAtoms
