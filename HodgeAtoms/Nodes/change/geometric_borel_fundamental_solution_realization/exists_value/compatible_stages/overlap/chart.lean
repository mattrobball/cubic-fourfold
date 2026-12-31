module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle

import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.section_fwd
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.section_inj
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.section_rev
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.chart_legs
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.torsor_sections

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

/-- The quotient of the product of the two torsors by the diagonal action is a scheme chart of the
overlap of the two stable pairs. -/
theorem exists_overlap_of_bundle {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d)
    (W : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ c.pair.torsorObject.E ⟶ (Over.map a.pair.quotient.hom).obj W)
    (w : (Over.map a.pair.quotient.hom).obj W ⟶ c.pair.quotient)
    (hW : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := T t) (X := a.pair.torsorObject.E))
        (ModObj.smul (M := T t) (X := c.pair.torsorObject.E)) a.pair.torsorObject.π W cover)
    (hw : IsPullback cover (snd a.pair.torsorObject.E c.pair.torsorObject.E) w c.pair.torsorObject.π) :
    ∃ O : StablePairOverlap a c, O.W = (Over.map a.pair.quotient.hom).obj W := by
  let A := a.pair.torsorObject
  let C := c.pair.torsorObject
  have H := fun {U : Scheme.{u}} (q : U ⟶ a.pair.quotient.left) =>
    overlap_section_exists a c W cover w hW hw q
  dsimp only at H
  choose sec hsec using fun {U : Scheme.{u}} (q : U ⟶ a.pair.quotient.left) z =>
    (H q z).exists
  obtain ⟨L, he, hf⟩ := twoFiber_torsorPair_of_sections A C (𝟙 C.E)
    a.classifying.left c.classifying.left a.classifies.some c.classifies.some
    (E := W) cover.left (fun q t v => sec q ⟨t, v⟩)
    (fun q t v => hsec q ⟨t, v⟩)
    (fun {U} q z z' h => overlap_section_unique a c W cover w hW hw q (sec q z) z z'
      (hsec q z) (by change sec q z = sec q z' at h; rw [h]; exact hsec q z'))
    (fun {U} q σ => by
      obtain ⟨⟨t, v⟩, hv⟩ := overlap_section_surjective a c W cover w hW hw q σ
      exact ⟨t, v, (H q ⟨t, v⟩).unique (hsec q _) hv⟩)
  exact overlap_chart_from_first a c W L he hf

end HodgeAtoms.Stack
