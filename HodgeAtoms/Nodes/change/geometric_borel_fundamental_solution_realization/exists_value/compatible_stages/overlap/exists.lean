module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.bundle
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.chart

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Any two stable pairs have a scheme chart of their overlap. -/
theorem exists_stablePairOverlap {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d) :
    Nonempty (StablePairOverlap a c) := by
  obtain ⟨W, cover, w, hW, hw⟩ := exists_overlap_bundle a c
  exact ⟨(exists_overlap_of_bundle a c W cover w hW hw).choose⟩

end HodgeAtoms.Stack
