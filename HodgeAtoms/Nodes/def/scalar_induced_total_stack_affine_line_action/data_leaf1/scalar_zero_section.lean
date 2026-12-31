module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_coherence

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_zero_section"]
def scalarZeroSection : X ⟶ totalStack P where
  app a := (scalarZeroApp L a.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (scalarZeroRestriction L f.as.unop)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
    simp
  naturality_id := (scalarZeroRestriction_coherence L).1
  naturality_comp := (scalarZeroRestriction_coherence L).2

end HodgeAtoms.Stack
