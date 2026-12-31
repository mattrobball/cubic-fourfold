module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

theorem existsSchemeModelSquare_over
    {X S : StackInGroupoids.{0}} (π : StackInGroupoids.Hom X S)
    {T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (R : SpaceRep π t) {D : Scheme.{0}} (d : D ⟶ T) (e : R.space ≅ yoneda.obj D)
    (he : e.hom ≫ yoneda.map d = R.toBase) :
    ∃ k : StackInGroupoids.Hom (schemeStack D) X,
      Nonempty (TwoCartesianSquareAt π t k (schemeStackMap d)) := by
  have hd : yoneda.preimage (e.symm.hom ≫ R.toBase) = d := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, ← he, Iso.symm_hom, Iso.inv_hom_id_assoc]
  have h := spaceRep_isTwoCartesian π t R e.symm
  dsimp only at h
  rw [hd] at h
  obtain ⟨Q, ha, hf, hs⟩ := h
  exact ⟨_, ⟨TwoCartesianSquareAt.mk Q ha hf hs⟩⟩

end HodgeAtoms.Stack
